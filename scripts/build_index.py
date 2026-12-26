#!/usr/bin/env python3
"""Build the searchable catalog and Markdown index from inventory + reviewed coverage."""
from pathlib import Path
import argparse
import collections
import json
import re

ROOT = Path(__file__).resolve().parents[1]
STATUSES = {'notes', 'proved', 'mathematics', 'conditional', 'partial', 'definition', 'external-project', 'not-started', 'pending-verification'}


def status_label(code):
    if code == 'notes':
        return 'Lecture reference only'
    if code == 'mathematics':
        return 'Lean-checked (mathematical content only)'
    return 'Lean-checked' if code == 'proved' else code


def status_counts(counts):
    return ', '.join(f'{status_label(k)} ({n})' for k, n in sorted(counts.items()))


def read_json(name):
    return json.loads((ROOT/'docs'/name).read_text(encoding='utf-8'))


def without_comments_and_strings(text):
    """Preserve line numbers; handle nested Lean block comments and string escapes."""
    out, index, depth, string = [], 0, 0, False
    while index < len(text):
        pair, ch = text[index:index+2], text[index]
        if depth:
            if pair == '/-':
                depth += 1; out.extend('  '); index += 2; continue
            if pair == '-/':
                depth -= 1; out.extend('  '); index += 2; continue
            out.append('\n' if ch == '\n' else ' ')
        elif string:
            if ch == '\\' and index+1 < len(text):
                out.extend('  '); index += 2; continue
            if ch == '"':
                string = False
            out.append('\n' if ch == '\n' else ' ')
        elif pair == '/-':
            depth = 1; out.extend('  '); index += 2; continue
        elif pair == '--':
            stop = text.find('\n', index)
            if stop < 0:
                stop = len(text)
            out.extend(' '*(stop-index)); index = stop; continue
        elif ch == '"':
            string = True; out.append(' ')
        else:
            out.append(ch)
        index += 1
    if depth or string:
        raise ValueError('Unterminated Lean comment or string')
    return ''.join(out)


def same_congruence_lemma(first, path, line):
    """The two independent developments of III.2.88 and 94 use the same theorem.
    Check both copies before giving the earlier source as the canonical link.
    """
    if (first['file'] != 'ANNS/ChapterIII/PshOpenAtlas.lean'
            or path.relative_to(ROOT).as_posix() != 'ANNS/ChapterIII/RemovablePshAlgebra.lean'):
        return False

    def proof(source, n):
        lines = source.read_text(encoding='utf-8').splitlines()
        if lines[n + 1].strip():
            return ''
        return '\n'.join(lines[n - 1:n + 1])

    original = proof(ROOT / first['file'], first['line'])
    duplicate = proof(path, line)
    return (original.startswith('theorem PshOn.congr (h :') and
            duplicate == original.replace('(h :', '(hu :').replace('(h _ hx)', '(hu _ hx)'))


def declaration_index():
    """Locate explicit declarations; the generated Lean file checks every referenced name."""
    result = {}
    # Path ordering differs on Windows and Linux when a CamelCase boundary differs.
    # Use the same case-sensitive string ordering on every platform.
    sources = (path for tree in ('ANNS', 'ANNSUeda', 'ANNSUedaBridge')
               for path in (ROOT/tree).rglob('*.lean'))
    for path in sorted(sources, key=lambda p: p.as_posix()):
        namespace = []
        for line_number, line in enumerate(without_comments_and_strings(path.read_text(encoding='utf-8')).splitlines(), 1):
            match = re.match(r'^namespace (\S+)\s*$', line)
            if match:
                namespace.append(match.group(1))
                continue
            if namespace and line.strip() == 'end '+namespace[-1]:
                namespace.pop()
            match = re.match(r'^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|public|protected) )*(theorem|lemma|def|abbrev|structure|class|inductive) ([^\s(:]+)', line)
            # A named exercise can itself be an instance, e.g. the category in II.3.94.
            if match is None:
                match = re.match(r'^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|public|protected) )*(instance) ((?:mini_)?exercise_[^\s(:]+)', line)
            if match is None:
                # A scoped local-ring instance is an entry point in III.1.30.
                match = re.match(r'^scoped (instance) ([^\s(:\[]+)\s*:', line)
            if match is None:
                # Named instances cited on p. 365 and in III.2.65.
                match = re.match(r'^(instance) (compactAlgebra_complete|mono_inclusion)\s', line)
            if match is None and path.parent.name == 'ANNSUedaBridge' and path.stem in (
                    'FormalClosedKernel', 'FormalClosedModule', 'FormalTensorPulled',
                    'FormalIVStalkFormula', 'FormalIVStageComparison', 'FormalIVGerms', 'NeighborhoodModelCategory'):
                # Named instances in the constructions of IV.1.6, IV.2.14 and IV.2.16–19.
                match = re.match(r'^(?:scoped )?(instance) (level_epi|project_epi|formalModuleAt|indexDirected|indexNonempty|indexOrder|toStage_epi|system|repSetoid|proposition_1_6)\s', line)
            if match is None and path.parent.name == 'ANNSUedaBridge' and path.stem in ('CenterAdjunctionFunctors', 'IdealGradeProjection', 'LiftDiagram', 'Ueda81Bundle', 'Ueda81InternalHom'):
                # Named instances used by the Chapter IV and V constructions.
                match = re.match(r"^(?:scoped )?(instance) (coordAlgebra|faithful_E|fiberGroup|full_E|mapsGroup|projection_epi)\s", line)
            if match:
                name = '.'.join(namespace+[match.group(2)])
                if name in result:
                    if (name == 'ANNS.ChapterIII.ComplexGeometry.Atlas.PshOn.congr'
                            and same_congruence_lemma(result[name], path, line_number)):
                        continue
                    raise ValueError(f'Duplicate declaration: {name}')
                result[name] = dict(name=name, kind=match.group(1),
                                    module='.'.join(path.relative_to(ROOT).with_suffix('').parts),
                                    file=path.relative_to(ROOT).as_posix(), line=line_number)
    return result


def chapter_products(rows, number):
    """Render short, typechecked citations alongside both subject indexes."""
    labels = read_json(f'chapter-{number.lower()}-ja.json')
    english = read_json(f'chapter-{number.lower()}-en.json')
    selected = read_json('entrypoints.json')
    chapter = [r for r in rows if r['chapter'] == number and
               (r['status'] in ('proved', 'definition', 'mathematics', 'conditional')
                or (r['status'] == 'partial' and r['id'] in selected))]
    expected = {r['id'] for r in chapter}
    if set(english) != expected or set(labels) != expected or not expected.issubset(selected):
        raise ValueError(f'Missing or unexpected item in Chapter {number} lookup')
    sample = 'I.7.37' if number == 'I' else 'II.3.65'
    guide = 'CHAPTER_I.md' if number == 'I' else 'CHAPTER_II_052.md'
    if number == 'III':
        sample, guide = 'III.1.41', 'CHAPTER_III.ja.md'
    title = f'# Chapter {number}　番号別早見表'
    body = [title, '',
            '番号から証明の範囲へ、宣言名から Lean の該当行へ移動できます。列の数字は印刷ページです。',
            '演習には Appendix の解答開始ページを載せています。定義・記号には「定義」を付けました。',
            '各行に一つの宣言を示しています。関連する主要な宣言は '
            f'`python3 scripts/lookup.py {sample} --lean` のように検索できます。',
            '', f'[使い方と適用範囲]({guide}) ・ [全章の索引](THEOREM_INDEX.md)', '']
    if number == 'II':
        body.extend(['第II章の全節と章末問題を扱います。講義ノートの [Siegel の優収束定理 II.1.1](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=225)（本文207頁）は `Siegel` や `優収束` で検索できます。§1 の7項目は [この用例](../Examples/Siegel.lean) と同じく、`import ANNS.ChapterII.Siegel` で使えます。',
                     '宣言が多いときは `--limit 3` で先頭の 3 件を、`--match formula73` で関連する宣言を選べます。', ''])
        if any(r['status'] == 'partial' for r in chapter):
            body.extend(['「部分」の残件は `--lean` のコメントにも表示されます。', ''])
    body += [f'[English](CHAPTER_{number}_LOOKUP.en.md)', '']
    total = len(chapter)
    definitions = sum(r['status'] == 'definition' for r in chapter)
    conditional = sum(r['status'] == 'conditional' for r in chapter)
    summary = (f'Lean checked the proofs for {total - definitions - conditional} entries. '
               f'{conditional} further proofs require explicit external inputs. '
               f'The other {definitions} record definitions or conventions.'
               if conditional else
               f'Lean checked the proofs for {total - definitions} entries. The other {definitions} record definitions or conventions.')
    partial = sum(r['status'] == 'partial' for r in chapter)
    if partial:
        complete = total - definitions - conditional - partial
        summary = (f'{complete} entries have Lean-checked proofs, {conditional} {"requires" if conditional == 1 else "require"} additional inputs, '
                   f'{partial} {"entry covers" if partial == 1 else "entries cover"} part of the statement and {definitions} record definitions or notation.')
    en = [f'# Chapter {number} by number', '',
             f'[日本語](CHAPTER_{number}_LOOKUP.md) · [All chapters](THEOREM_INDEX.md)', '',
             'Select a number for the scope and a declaration for its source. Pages refer to the printed notes.',
             'The headings summarize each topic. The Appendix column points to solutions.', '',
             summary,
             'Check the match with the original statement separately.', '']
    if number == 'II':
        en += ['This table covers all of Chapter II and its end exercises. To find [Siegel’s majorant theorem, II.1.1](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=225) on p. 207, search the lecture notes for `Siegel` or `優収束`. Use `import ANNS.ChapterII.Siegel` for II.1.1–7. See the [example](../Examples/Siegel.lean).',
                  'In the repository root, run `python3 scripts/lookup.py II.3.65 --lean --limit 3` for a short example.', '']
    if number == 'III':
        body.extend(['III.1.1–45、III.2.1–209（Question 2件を除く）、III.3.1–24・26–30、章末問題 III.1–3 の全番号に対応します。部分形式化の範囲と仮定は各項目で確認できます。III.1.37 は式 (135) など数学的内容に限ります。',
                     'III.2.55 の適合三角形分割は実解析的三角形分割の構成を含みます。III.2.72 では全体を一つの射で解消し、相対コンパクトな各開集合への制限が有限段に分解します。大域的な中心の順序も開集合への制限と両立します。[反例](RESOLUTION.ja.md)は全空間で一つの自然数列を要求した旧入力に対するものです。III.2.71 の主化は任意次元でコンパクト集合の近傍について証明しています。被約曲線や特異点ごとに正規交差超曲面となる被約空間では特異点解消も得られます。III.2.100 の特異解析集合への制限には、正則部分の誘導体積に関する局所可積分性を使います。滑らかな固有モデルは不要です。補足表の式 (202) と (203) では、整数基本サイクルを構成して証明します。[追加仮定と使用箇所の一覧](ASSUMPTIONS.md)で個々の前提を確認できます。',
                     '[式 (120)–(135)、(138)–(186)、(196)–(204)、(218)–(220)、(229)–(230)、(246)、(395) と本文5か所の補足表](CHAPTER_III_SUPPLEMENT.md) も参照できます。', ''])
        en.extend(['This index lists III.1.1–45, III.2.1–209 (except the two Questions), III.3.1–24, III.3.26–30 and Exercises III.1–3. Check the status of each entry for partial results and additional hypotheses. See also the [formulas and text passages](CHAPTER_III_SUPPLEMENT.md). For III.1.37 only the mathematical content is included.',
                   'III.2.55 includes the construction of a compatible real analytic triangulation. III.2.72 gives one global resolution with a finite factorization on each relatively compact open subset. The ordered centers restrict to each open set. A [counterexample](RESOLUTION.md) refutes the old global sequence requirement. III.2.71 proves principalization in any dimension near a compact set. Reduced curves and reduced spaces with normal crossing hypersurface models at their singular points admit resolutions directly. For restriction in III.2.100, local integrability with respect to the induced volume on the regular locus suffices. In the supplement, (202) and (203) now use integral fundamental cycles. The [assumption registry](ASSUMPTIONS.md) lists these hypotheses.',
                   'See the [guide to Chapter III](CHAPTER_III.md) for the assumptions and use of Oka.', ''])
    imports, checks, section = {}, [], None
    for row in chapter:
        ident = row['id']
        current = ident.split('.')[1]
        if section != current:
            if section is not None:
                body.append('')
            section = current
            body.extend(['## ' + ('章末問題' if section == 'Ex' else '§' + section), '',
                         '| ANNS | 内容 | 本文 | Appendix | 宣言の例 |', '| --- | --- | ---: | ---: | --- |'])
            en.extend(['', '## ' + ('Exercises' if section == 'Ex' else '§' + section), '',
                       '| ANNS | Topic | Page | Appendix | Example declaration |',
                       '| --- | --- | ---: | ---: | --- |'])
        entries = selected[ident]
        by_name = {x['name']: x for x in row['lean_locations']}
        if not entries or len(set(entries)) != len(entries) or not set(entries).issubset(by_name):
            raise ValueError(f'Invalid Chapter {number} declarations for ' + ident)
        solution = row.get('appendix_solution')
        if row['kind'] in {'Mini-Exercise', 'Exercise'} and not solution:
            raise ValueError('Missing Appendix reference for ' + ident)
        page = solution['printed_page'] if solution else '—'
        tag = {'definition': '定義　', 'conditional': '仮定付き　', 'partial': '部分形式化　', 'mathematics': '数学的内容　', 'proved': ''}.get(row['status'], row['status'] + '　')
        link = 'THEOREM_INDEX.md#' + ident.replace('.', '-').lower()
        lead = by_name[entries[0]]
        body.append(f'| [{ident}]({link}) | {tag}{labels[ident]} | {row["printed_page"]} | {page} | '
                    f'[`{lead["name"]}`](../{lead["file"]}#L{lead["line"]}) |')
        label = 'Definition · ' if row['status'] == 'definition' else ''
        if row['status'] == 'mathematics':
            label = 'Mathematical content · '
        elif row['status'] == 'conditional':
            label = 'Conditional · '
        elif row['status'] == 'partial':
            label = 'Partially formalized · '
        en.append(body[-1].replace(tag + labels[ident], label + english[ident], 1))
        checks.extend(['', '-- ANNS ' + ident])
        for name in entries:
            imports[by_name[name]['module']] = None
            checks.append('#check ' + name)
    source = [f'-- Generated by scripts/build_index.py from the Chapter {number} short citations.']
    source += ['import ' + mod for mod in imports]
    return {f'docs/CHAPTER_{number}_LOOKUP.md': '\n'.join(body) + '\n',
            f'docs/CHAPTER_{number}_LOOKUP.en.md': '\n'.join(en) + '\n',
            f'Verification/Chapter{number}Check.lean': '\n'.join(source + checks) + '\n'}


def supplement_products(api):
    """Keep formulas and page references separate from the numbered inventory."""
    parts = read_json('chapter-iii-supplement.json')
    guide = ['# Chapter III · Formulas and text passages', '',
             '[Chapter III](CHAPTER_III.md) · [第III章](CHAPTER_III.ja.md) · [Numbered entries](CHAPTER_III_LOOKUP.en.md)', '',
             'Parentheses refer to printed formulas. P denotes the first printed page of a passage.',
         'The [estimate (187)](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=483) is indexed under [III.2.113](THEOREM_INDEX.md#iii-2-113).',
         '式 (187) は [III.2.113](THEOREM_INDEX.md#iii-2-113) に収録しています。', '',
             'These 86 references supplement the numbered entries in Chapter III. Choose a page to read the notes or expand a list to open a declaration.', '',
             '丸括弧は式番号、P は本文の開始ページです。第III章の番号付き280項目を補う86か所の該当ページと宣言を示します。', '',
             '```sh', "python3 scripts/lookup.py 'III.1.(120)' --lean --limit 2",
             'python3 scripts/lookup.py III.1.P369 --lean --all',
             "python3 scripts/lookup.py 'III.2.(145)' --lean --limit 2", '```', '']
    for key, data in parts.items():
        locations = [api[name] for name in data['lean_declarations']]
        page = data['printed_page']
        url = f'https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page={data["pdf_page"]}'
        guide += [f'## {key} · {data["en"]}', '', f'[{data["ja"]} · p. {page}]({url})', '']
        if data['status'] == 'partial':
            guide += ['**Partially formalized / 部分形式化**', '', data['remaining'], '']
        if data['status'] == 'conditional':
            guide += ['**Conditional / 仮定付き** · ' + ', '.join(
                f'[{item}](ASSUMPTIONS.md#{item})' for item in data['external_inputs']), '']
        guide += [
                  *([data['scope_en'], ''] if data.get('scope_en') else []),
                  data['scope_ja'], '', '<details>', f'<summary>{len(locations)} Lean declarations / 宣言</summary>', '']
        guide += [f'- [`{x["name"]}`](../{x["file"]}#L{x["line"]})' for x in locations]
        guide += ['', '</details>', '']
    return {'docs/CHAPTER_III_SUPPLEMENT.md': '\n'.join(guide)}


def products():
    inventory, exercises, coverage = read_json('inventory.json'), read_json('exercises.json'), read_json('coverage.json')
    if len(inventory) != 651 or len(exercises) != 13:
        raise ValueError('Expected 651 numbered items and 13 chapter-end exercises')
    # The original inventory is restricted to Chapters I–III. Append the
    # manually reviewed entries using the same ANNS 1.2 page convention.
    ueda = read_json('ueda-index.json')
    if [r['id'] for r in ueda] != ['IV.1.1', 'IV.1.2', 'IV.1.3', 'IV.1.4', 'IV.1.5', 'IV.1.6', 'IV.1.7', 'IV.1.9', 'IV.1.10', 'IV.1.11', 'IV.1.13', 'IV.1.14', 'IV.1.22', 'IV.2.1', 'IV.2.3', 'IV.2.4', 'IV.2.5', 'IV.2.6', 'IV.2.7', 'IV.2.8', 'IV.2.9', 'IV.2.10', 'IV.2.11', 'IV.2.13', 'IV.2.14', 'IV.2.15', 'IV.2.16', 'IV.2.17', 'IV.2.18', 'IV.2.19', 'IV.2.20', 'IV.2.21', 'IV.2.22', 'IV.2.23', 'IV.2.24', 'IV.2.25', 'IV.2.26', 'IV.2.27', 'IV.2.28', 'IV.2.29', 'IV.2.30', 'IV.3.2', 'IV.3.3', 'IV.3.4', 'IV.3.5', 'IV.3.6', 'IV.3.7', 'IV.3.8', 'IV.3.9', 'IV.6.1', 'IV.6.2', 'IV.6.3', 'IV.6.4', 'IV.6.5', 'IV.6.6', 'IV.6.7', 'IV.6.8', 'IV.6.9', 'IV.6.14', 'IV.6.15', 'IV.7.1', 'IV.7.2', 'IV.7.3', 'IV.7.4', 'IV.8.1', 'IV.8.3', 'IV.8.4', 'IV.8.5', 'IV.8.7', 'IV.8.8', 'IV.8.11', 'IV.8.13', 'V.2.1', 'V.3.4', 'V.3.6', 'V.4.4', 'V.4.5', 'V.4.6', 'V.4.7', 'V.4.8', 'V.4.10'] or any(
            r['printed_page'] + 18 != r['pdf_page'] or r['id'] not in coverage
            or not r['en'] or not r['ja'] for r in ueda):
        raise ValueError('Missing or inconsistent Ueda entries')
    inventory = sorted(inventory+exercises+ueda,
                       key=lambda r: (('I', 'II', 'III', 'IV', 'V').index(r['chapter']), r['section'] or 1000,
                                      int(r['id'].split('.')[-1])))
    api = declaration_index()
    registry = read_json('external-inputs.json')
    inputs = {item['id']: item for item in registry['inputs']}
    if len(inputs) != len(registry['inputs']):
        raise ValueError('External input IDs must be unique')
    pending = registry.get('authorized_pending_inputs', [])
    pending_ids = [item['id'] for item in pending]
    if len(set(pending_ids)) != len(pending_ids) or set(pending_ids) & set(inputs):
        raise ValueError('Pending input IDs must be unique and separate from active inputs')
    for item in pending:
        if item.get('status') != 'authorized-not-instantiated' or item.get('used_by') != [] or \
                not item.get('authorization') or not item.get('source') or not item.get('anns_locations') or \
                item.get('formal_declaration') not in api or item.get('geometric_data') not in api or \
                not item.get('remaining_before_activation') or \
                any(name not in api for name in item.get('proved_parameterized_consequences', [])):
            raise ValueError(f'Incomplete or already used pending input: {item["id"]}')
    for item in inputs.values():
        if item.get('representation') != ('explicit-data-parameter' if item['id'] == 'oriented-surface-triangulation'
                                             else 'explicit-proposition-parameter') or \
                item.get('formal_declaration') not in api or not item.get('source') or \
                not item.get('anns_locations') or not item.get('used_by'):
            raise ValueError(f'Incomplete external input record: {item["id"]}')
    ids = {r['id'] for r in inventory}
    if len(ids) != len(inventory):
        raise ValueError('Inventory IDs must be unique')
    for item in registry.get('discharged_inputs', []):
        former_ids = ids
        if item.get('id') == 'smooth-oriented-triangulation':
            supplement = read_json('chapter-iii-supplement.json')
            former_ids = {'III.2.(202)', 'III.2.(203)'}
            if set(item.get('formerly_used_by', [])) != former_ids or item.get('used_by') or any(
                    supplement[k]['status'] != 'proved' or supplement[k]['external_inputs'] for k in former_ids):
                raise ValueError('Invalid discharge of smooth triangulation for (202) and (203)')
        if item.get('status') != 'proved' or item.get('representation') != 'proved-proposition' or \
                item.get('proof_declaration') not in api or item.get('formal_declaration') not in api or \
                not item.get('source') or not item.get('discharged_in') or \
                not item.get('formerly_used_by') or not set(item['formerly_used_by']) <= former_ids or \
                item.get('id') in inputs:
            raise ValueError(f'Incomplete discharged-input record: {item.get("id")}')
    unknown = set(coverage)-ids
    if unknown:
        raise ValueError(f'Unknown source IDs: {unknown}')
    for item in inventory:
        if item['kind'] in {'Exercise', 'Mini-Exercise'}:
            solution = item.get('appendix_solution')
            if not solution or not 806 <= solution['pdf_page'] <= 926 or \
                    solution['printed_page'] + 18 != solution['pdf_page']:
                raise ValueError(f'Missing or inconsistent Appendix solution location: {item["id"]}')
    rows = []
    for item in inventory:
        row = {**item, 'status': 'not-started', 'lean_declarations': [], 'scope': '',
               'external_inputs': [], 'remaining': '', 'mathlib_basis': []}
        row.update(coverage.get(item['id'], {}))
        if row['kind'] in {'Question', 'Problem', 'Conjecture'} and (
                row['status'] != 'notes' or row['lean_declarations'] or row['external_inputs']):
            raise ValueError('Only lecture references are permitted for ' + row['id'])
        if row['status'] not in STATUSES:
            raise ValueError(f'Invalid status: {row["id"]}')
        if row['status'] in {'proved', 'mathematics', 'conditional', 'partial', 'definition', 'pending-verification'} and not row['lean_declarations']:
            raise ValueError(f'Missing implementation: {row["id"]}')
        if row['status'] in {'proved', 'mathematics'} and row['remaining']:
            raise ValueError(f'A proved item cannot have an unimplemented clause: {row["id"]}')
        if bool(row['external_inputs']) != (row['status'] == 'conditional'):
            raise ValueError(f'External inputs must be displayed as conditional: {row["id"]}')
        for key in row['external_inputs']:
            if key not in inputs or row['id'] not in inputs[key]['used_by']:
                raise ValueError(f'Unregistered input use: {row["id"]}: {key}')
        for name in row['lean_declarations']:
            if name not in api:
                raise ValueError(f'Catalog points to missing declaration: {name}')
        row['lean_locations'] = [api[name] for name in row['lean_declarations']]
        rows.append(row)
    for key, item in inputs.items():
        actual = {r['id'] for r in rows if key in r['external_inputs']}
        if actual != set(item['used_by']):
            raise ValueError(f'External input use list is stale: {key}')
    counts = dict(collections.Counter(r['status'] for r in rows))
    math_kinds = {'Theorem', 'Lemma', 'Proposition', 'Corollary'}
    math_counts = dict(collections.Counter(r['status'] for r in rows if r['kind'] in math_kinds))
    exercise_counts = dict(collections.Counter(r['status'] for r in rows if r['kind'] in {'Exercise', 'Mini-Exercise'}))
    lines = ['# ANNS 1.2 theorem index', '',
             'Generated by `python scripts/build_index.py`. Edit `coverage.json`, not this file.', '',
             '**Lean-checked** means Lean verified proofs of the formal statements under the documented assumptions.',
             'Check correspondence with the notes separately. A partial entry covers a limited scope.',
             'A definition records a convention. Conditional results require the stated external inputs.',
             'External projects are separate. Pending entries await verification. Unstarted entries are listed for reference.', '',
             f'All {len(rows)} catalog entries include {status_counts(counts)}.', '',
             f'Exercises and mini-exercises include {status_counts(exercise_counts)}.', '',
             f'Theorems, lemmas, propositions and corollaries include {status_counts(math_counts)}.', '',
             'Printed page numbers are in ANNS; PDF page numbers count from the first PDF page.',
             'Citation mentions are automatically extracted from the text up to the next numbered item;',
             'they are not a dependency graph. See [assumptions](ASSUMPTIONS.md) and [source](source.json).', '']
    lines += ['For III.2.72 see [Locally finite resolution](RESOLUTION.md) · [局所有限な特異点解消](RESOLUTION.ja.md).',
              'For IV.3.4–6, IV.3.8–9 and IV.6.14 see [Jet series](JET_SERIES.md) · [ジェット級数](JET_SERIES.ja.md), '
              '[Cochain bounds](FLAT_BOUNDS.md) · [コチェインの評価](FLAT_BOUNDS.ja.md), '
              '[Flat line bundles](ELLIPTIC_LINE.md) · [平坦直線束](ELLIPTIC_LINE.ja.md).', '']
    lines += ['For IV.8.13 and V.4.6 see [Ueda theory](UEDA.md) · [上田理論](UEDA.ja.md). See also [Elliptic suspensions](SUSPENSION.md) · [楕円曲線の懸垂](SUSPENSION.ja.md).', '']
    lines += ['For IV.8.1, IV.8.8, IV.8.11 and V.4.10 see [Conjugacy jets and affine line bundles](JETS_AND_AFFINE.md) · [共役ジェットとアフィン直線束](JETS_AND_AFFINE.ja.md).', '']
    lines += ['For IV.1.1–7, 9–11, 13–14, 22, IV.2.1, 3, 5–11, 13–19, 21, 23, 25–26, 27, 28, 29, 30, IV.6.9 and V.4.7–8 see [Formal complex spaces and pluriharmonic primitives](FORMAL_SPACES.md) · [形式複素空間と多重調和な原始コチェイン](FORMAL_SPACES.ja.md).', '']
    lines += ['For IV.2.1, IV.2.4 and IV.2.20–22 see [Finite jets and inverse limits](JET_LIMIT.md) · [有限ジェットと逆極限](JET_LIMIT.ja.md).', '']
    lines += ['For IV.2.20, IV.2.22–24 and IV.6.4–5 see [Stalks and jets](ADIC_GERMS.md) · [茎とジェット](ADIC_GERMS.ja.md).', '']
    lines += ['For IV.2.23, IV.3.2–3, IV.3.7, IV.6.1–4 and IV.6.15 see [Formal principles](FORMAL_PRINCIPLE.md) · [形式原理](FORMAL_PRINCIPLE.ja.md).', '']
    for chapter in ('I', 'II', 'III', 'IV', 'V'):
        lines += [f'## Chapter {chapter}', '', '| ANNS | Kind | Page (PDF) | Appendix solution | Status | External inputs | Entry points |',
                  '| --- | --- | --- | --- | --- | --- | --- |']
        for row in rows:
            if row['chapter'] != chapter:
                continue
            retired = set(row.get('retired', []))
            links = '<br>'.join(f'[`{x["name"]}`](../{x["file"]}#L{x["line"]})' for x in row['lean_locations'] if x["name"] not in retired)
            sol = row.get('appendix_solution')
            solution = f'{sol["printed_page"]} ({sol["pdf_page"]})' if sol else '—'
            lines.append(f'| [{row.get("display_id", row["id"])}](#{row["id"].replace(".", "-").lower()}) | {row["kind"]} | '
                         f'{row["printed_page"]} ({row["pdf_page"]}) | {solution} | {status_label(row["status"])} | '
                         f'{", ".join(row["external_inputs"]) or "—"} | {links or "—"} |')
        lines += ['']
    lines += ['## Implemented scope and gaps', '']
    for row in rows:
        if row['status'] in {'not-started', 'external-project', 'notes'}:
            continue
        lines += [f'<a id="{row["id"].replace(".", "-").lower()}"></a>', '',
                  f'### {row["id"]}', '', f'**{status_label(row["status"])}** — {row["scope"]}', '']
        if row.get('retired'):
            lines += ['The [legacy declarations](RESOLUTION.md) use the refuted DesingularizationInput. These implications provide no geometric conclusion. The recommended declarations above avoid this premise.', '']
        if row['remaining']:
            lines += [f'Remaining: {row["remaining"]}', '']
        if row['external_inputs']:
            lines += ['External inputs: '+', '.join(
                f'`{key}` ([source and formal type](ASSUMPTIONS.md#{key}))'
                for key in row['external_inputs'])+'.', '']
        if row['mathlib_basis']:
            lines += ['mathlib: '+', '.join(f'`{name}`' for name in row['mathlib_basis'])+'.', '']
    # Inventory-only links still have stable anchors without generating hundreds of empty headings.
    lines += ['## Inventory-only anchors', '', '<!-- No proof is claimed by these anchors. -->', '']
    lines += [f'<a id="{row["id"].replace(".", "-").lower()}"></a>' for row in rows
              if row['status'] in {'not-started', 'external-project', 'notes'}]
    checks = ['-- Generated by scripts/build_index.py; verifies every catalog entry point.', 'import ANNS', '']
    checks += [f'#check {name}' for name in sorted(api)]
    checks += ['', '-- Documented upstream basis.']
    checks += [f'#check {name}' for name in sorted({n for r in rows for n in r['mathlib_basis']})]
    return {
        **chapter_products(rows, 'I'),
        **chapter_products(rows, 'II'),
        **chapter_products(rows, 'III'),
        **supplement_products(api),
        'docs/catalog.json': json.dumps(rows, ensure_ascii=False, indent=2)+'\n',
        'docs/api.json': json.dumps(list(api.values()), ensure_ascii=False, indent=2)+'\n',
        'docs/coverage-summary.json': json.dumps(dict(catalog_items=len(rows), numbered_items=len(inventory)-len(exercises),
                    chapter_end_exercises=13, exercise_items=sum(exercise_counts.values()),
                    exercise_status_counts=exercise_counts, status_counts=counts,
                    mathematical_statements=sum(math_counts.values()), mathematical_status_counts=math_counts,
                    explicit_declarations=len(api)), ensure_ascii=False, indent=2)+'\n',
        'docs/THEOREM_INDEX.md': '\n'.join(lines)+'\n',
        'Verification/CatalogCheck.lean': '\n'.join(checks)+'\n'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='fail if generated files are stale')
    args = parser.parse_args()
    stale = []
    for relative, text in products().items():
        path = ROOT/relative
        if args.check:
            if not path.exists() or path.read_text(encoding='utf-8') != text:
                stale.append(relative)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode('utf-8'))
    if stale:
        raise SystemExit('Stale generated files: '+', '.join(stale))
    print('Index is current.' if args.check else 'Generated catalog, declaration locations, index, and Lean checks.')


if __name__ == '__main__':
    main()
