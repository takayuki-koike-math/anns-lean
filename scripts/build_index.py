#!/usr/bin/env python3
"""Build the searchable catalog and Markdown index from inventory + reviewed coverage."""
from pathlib import Path
import argparse
import collections
import json
import re

ROOT = Path(__file__).resolve().parents[1]
STATUSES = {'proved', 'mathematics', 'conditional', 'partial', 'definition', 'external-project', 'not-started', 'pending-verification'}


def status_label(code):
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
    for path in sorted((ROOT/'ANNS').rglob('*.lean'), key=lambda p: p.as_posix()):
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
               r['status'] in ('proved', 'definition', 'mathematics', 'conditional')]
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
        body.extend(['§1 の Siegel は別プロジェクトです。ここには §2、§3 と章末問題を掲載しています。',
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
    en = [f'# Chapter {number} by number', '',
             f'[日本語](CHAPTER_{number}_LOOKUP.md) · [All chapters](THEOREM_INDEX.md)', '',
             'Select a number for the scope and a declaration for its source. Pages refer to the printed notes.',
             'The headings summarize each topic. The Appendix column points to solutions.', '',
             summary,
             'Check the match with the original statement separately.', '']
    if number == 'II':
        en += ['This table covers §§2–3 and the end exercises. §1 on Siegel belongs to a separate project.',
                  'In the repository root, run `python3 scripts/lookup.py II.3.65 --lean --limit 3` for a short example.', '']
    if number == 'III':
        body.extend(['III.1.1–45 と III.2.1–121、123–126、157、162–165、169、174 を収録しています。III.1.37 は式 (135) など数学的内容に限ります。',
                     '「仮定付き」の III.2.55 は[実解析的三角形分割](ASSUMPTIONS.md#real-analytic-triangulation)、III.2.57 は[局所主化](ASSUMPTIONS.md#local-principal-resolution)の存在を仮定します。III.2.71 は[局所主化の構成](ASSUMPTIONS.md#local-principalization)、III.2.72 は[局所有限な解消の塔](ASSUMPTIONS.md#desingularization-tower)を仮定します。III.2.71 の仮定から III.2.57 に必要な分解も得られます。III.2.88 の逆向きは、被約化の特異点での[正則円板による判定](ASSUMPTIONS.md#singular-disk-criterion)を仮定します。III.2.96・98・99・103 では一般の積分カレントの存在に III.2.72 を使います。III.2.103 は[有理数しきい値での解析性](ASSUMPTIONS.md#siu-rational-levels)、III.2.113 は[大域正則化](ASSUMPTIONS.md#global-regularization)を仮定します。III.2.56 は三角形分割が与えられた場合を扱います。',
                     '[式 (120)–(135)、(138)–(186)、(395) と本文5か所の補足表](CHAPTER_III_SUPPLEMENT.md) も参照できます。', ''])
        en.extend(['The table covers III.1.1–45 and III.2.1–121, 123–126, 157, 162–165, 169 and 174. See also the [formulas and text passages](CHAPTER_III_SUPPLEMENT.md). For III.1.37 only the mathematical content is included.',
                   'III.2.55 assumes [real analytic triangulation](ASSUMPTIONS.md#real-analytic-triangulation). III.2.57 assumes [local principalization](ASSUMPTIONS.md#local-principal-resolution). III.2.71 assumes [local principalization by blowups](ASSUMPTIONS.md#local-principalization). This gives the input to III.2.57. III.2.72 assumes a [locally finite resolution tower](ASSUMPTIONS.md#desingularization-tower). The converse in III.2.88 uses the [disk criterion at singular points](ASSUMPTIONS.md#singular-disk-criterion) of the reduction. III.2.96, 98, 99 and 103 use III.2.72 for general existence of integration currents. III.2.103 assumes [analyticity at rational levels](ASSUMPTIONS.md#siu-rational-levels). III.2.113 assumes [global regularization](ASSUMPTIONS.md#global-regularization). III.2.56 starts with a given triangulation.',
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
        tag = {'definition': '定義　', 'conditional': '仮定付き　', 'partial': '部分　', 'mathematics': '数学的内容　', 'proved': ''}.get(row['status'], row['status'] + '　')
        link = 'THEOREM_INDEX.md#' + ident.replace('.', '-').lower()
        lead = by_name[entries[0]]
        body.append(f'| [{ident}]({link}) | {tag}{labels[ident]} | {row["printed_page"]} | {page} | '
                    f'[`{lead["name"]}`](../{lead["file"]}#L{lead["line"]}) |')
        label = 'Definition · ' if row['status'] == 'definition' else ''
        if row['status'] == 'mathematics':
            label = 'Mathematical content · '
        elif row['status'] == 'conditional':
            label = 'Conditional · '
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
             'These 71 references supplement the 177 numbered entries in Chapter III. Choose a page to read the notes or expand a list to open a declaration.', '',
             '丸括弧は式番号、P は本文の開始ページです。第III章の番号付き177項目を補う71か所の該当ページと宣言を示します。', '',
             '```sh', "python3 scripts/lookup.py 'III.1.(120)' --lean --limit 2",
             'python3 scripts/lookup.py III.1.P369 --lean --all',
             "python3 scripts/lookup.py 'III.2.(145)' --lean --limit 2", '```', '']
    for key, data in parts.items():
        locations = [api[name] for name in data['lean_declarations']]
        page = data['printed_page']
        url = f'https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page={data["pdf_page"]}'
        guide += [f'## {key} · {data["en"]}', '', f'[{data["ja"]} · p. {page}]({url})', '']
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
    inventory = sorted(inventory+exercises,
                       key=lambda r: (len(r['chapter']), r['section'] or 1000,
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
        if item.get('representation') != 'explicit-proposition-parameter' or \
                item.get('formal_declaration') not in api or not item.get('source') or \
                not item.get('anns_locations') or not item.get('used_by'):
            raise ValueError(f'Incomplete external input record: {item["id"]}')
    ids = {r['id'] for r in inventory}
    if len(ids) != len(inventory):
        raise ValueError('Inventory IDs must be unique')
    for item in registry.get('discharged_inputs', []):
        if item.get('status') != 'proved' or item.get('representation') != 'proved-proposition' or \
                item.get('proof_declaration') not in api or item.get('formal_declaration') not in api or \
                not item.get('source') or not item.get('discharged_in') or \
                not item.get('formerly_used_by') or not set(item['formerly_used_by']) <= ids or \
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
        if item['chapter'] == 'II' and item['section'] == 1:
            row.update(status='external-project', scope='User-managed SiegelMajorant project; excluded from this library.',
                       remaining='Pin and independently verify a package bridge before importing it here.')
        row.update(coverage.get(item['id'], {}))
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
    for chapter in ('I', 'II', 'III'):
        lines += [f'## Chapter {chapter}', '', '| ANNS | Kind | Page (PDF) | Appendix solution | Status | External inputs | Entry points |',
                  '| --- | --- | --- | --- | --- | --- | --- |']
        for row in rows:
            if row['chapter'] != chapter:
                continue
            links = '<br>'.join(f'[`{x["name"]}`](../{x["file"]}#L{x["line"]})' for x in row['lean_locations'])
            sol = row.get('appendix_solution')
            solution = f'{sol["printed_page"]} ({sol["pdf_page"]})' if sol else '—'
            lines.append(f'| [{row.get("display_id", row["id"])}](#{row["id"].replace(".", "-").lower()}) | {row["kind"]} | '
                         f'{row["printed_page"]} ({row["pdf_page"]}) | {solution} | {status_label(row["status"])} | '
                         f'{", ".join(row["external_inputs"]) or "—"} | {links or "—"} |')
        lines += ['']
    lines += ['## Implemented scope and gaps', '']
    for row in rows:
        if row['status'] in {'not-started', 'external-project'}:
            continue
        lines += [f'<a id="{row["id"].replace(".", "-").lower()}"></a>', '',
                  f'### {row["id"]}', '', f'**{status_label(row["status"])}** — {row["scope"]}', '']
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
              if row['status'] in {'not-started', 'external-project'}]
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
        'docs/coverage-summary.json': json.dumps(dict(catalog_items=len(rows), numbered_items=651,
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
