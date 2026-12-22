#!/usr/bin/env python3
"""Find ANNS lecture pages and Lean entry points by number, title or declaration."""
from pathlib import Path
import argparse
import json
import re
import sys
import unicodedata

from build_index import status_label

ROOT = Path(__file__).resolve().parents[1]


def plain_name(text):
    """Ignore accents on Latin letters while retaining Japanese voicing marks."""
    text = unicodedata.normalize('NFKC', text).casefold()
    text = re.sub(r'([a-z])[\u0300-\u036f]+', r'\1', unicodedata.normalize('NFD', text))
    text = unicodedata.normalize('NFC', text).replace('œ', 'oe').replace('æ', 'ae').replace('ł', 'l')
    return re.sub(r"['’]s\b|[\s・‐‑‒–—−-]", '', text)


def packaged(number):
    return number.startswith(('II.1.', 'III.3.', 'IV.', 'V.'))


def add_references(rows, labels, english):
    book = json.loads((ROOT/'docs/lecture-index.json').read_text(encoding='utf-8'))
    catalog = {r['id']: r for r in rows}
    for number, row in catalog.items():
        if packaged(number) and number in english and row['lean_declarations']:
            row.update(en=english[number], ja=labels[number],
                       pdf_url=f"https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page={row['pdf_page']}")
    for ref in book['references']:
        key = ref['id']
        labels[key], english[key] = ref['ja'], ref['en']
        # Keep the original catalog status and any local partial declarations.
        row = catalog.get(key)
        if row is None:
            row = dict(id=key, chapter=ref['chapter'], kind=ref['kind'], title=ref['title'],
                       status=ref['status'], printed_page=ref['page'], pdf_page=ref['pdf'],
                       mathlib_basis=[], lean_declarations=[], lean_locations=[],
                       external_inputs=[], remaining='', scope='')
            rows.append(row)
        row.update(en=ref['en'], ja=ref['ja'], lecture_status=ref['status'],
                   pdf_url=f"https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page={ref['pdf']}")
    return book['keywords']


def main():
    # JSON and mathematical symbols must also work when Windows redirects stdout.
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('query', nargs='?', default='')
    parser.add_argument('--status', choices=['proved', 'mathematics', 'conditional', 'partial', 'definition', 'external-project', 'not-started', 'pending-verification',
                                            'external', 'notes'],
                        help='external and notes select separate projects and lecture references, respectively')
    output = parser.add_mutually_exclusive_group()
    output.add_argument('--json', action='store_true')
    output.add_argument('--lean', action='store_true',
                        help='emit import and #check lines for an exact number, selecting key APIs where available')
    parser.add_argument('--all', action='store_true',
                        help='with --lean, include every indexed declaration, selected names first')
    parser.add_argument('--match', metavar='TEXT',
                        help='with --lean, filter all declarations by name or module (case insensitive)')
    parser.add_argument('--limit', type=int, metavar='N',
                        help='with --lean, emit at most N declarations')
    args = parser.parse_args()
    if (args.all or args.match is not None or args.limit is not None) and not args.lean:
        parser.error('--all, --match and --limit require --lean')
    if args.limit is not None and args.limit < 1:
        parser.error('--limit must be positive')
    if args.match is not None and not args.match.strip():
        parser.error('--match needs a nonempty search term')
    rows = json.loads((ROOT/'docs/catalog.json').read_text(encoding='utf-8'))
    labels = json.loads((ROOT/'docs/chapter-i-ja.json').read_text(encoding='utf-8'))
    labels.update(json.loads((ROOT/'docs/chapter-ii-ja.json').read_text(encoding='utf-8')))
    labels.update(json.loads((ROOT/'docs/chapter-iii-ja.json').read_text(encoding='utf-8')))
    english = {key: text for chapter in ('i', 'ii', 'iii')
               for key, text in json.loads((ROOT/f'docs/chapter-{chapter}-en.json').read_text(encoding='utf-8')).items()}
    ueda = json.loads((ROOT/'docs/ueda-index.json').read_text(encoding='utf-8'))
    for item in ueda:
        labels[item['id']], english[item['id']] = item['ja'], item['en']

    def normalized(text):
        return re.sub(r'[‐‑‒–−]', '-', unicodedata.normalize('NFKC', text).casefold())

    query = normalized(args.query).strip().removeprefix('anns ').rstrip('.')
    if query in {'formula 309','equation 309','iv.7.(309)','式(309)'}: query = '(309)'
    query = re.sub(r'^(?:mini[ -]exercise|lemma|theorem|remark|corollary|example|definition|proposition|question|problem|conjecture|notation|問題|予想|記号|定理|命題|例|系|補題|定義|小演習|注意)\s*(?=(?:i{1,3}|iv|v|a)\.)', '', query)
    if re.fullmatch(r'(?:岡|oka)[\s・—-]*(?:カルタン|cartan)(?:の(?:基本)?定理)?', query):
        query = 'oka-cartan'
    match = re.fullmatch(r'(?:exercise|章末問題)\s*(i{1,3})\.(\d+)', query)
    if match:
        query = f'{match[1]}.ex.{match[2]}'
    # Equation (187) is part of Theorem III.2.113. III.2.187 is a separate entry.
    estimate = re.fullmatch(r'(?:(?:iii\.2\.|式|formula|equation|eq\.?)\s*)?\(\s*187\s*\)|(?:式|formula|equation|eq\.?)\s*187', query)
    if estimate:
        query = 'iii.2.113'
    formula = re.fullmatch(r'(?:(?:式|formula|equation|eq\.?)\s*)?\(\s*(164|168|172|173|175|202|203|204)\s*\)|(?:式|formula|equation|eq\.?)\s*(164|168|172|173|175|202|203|204)', query)
    if formula:
        query = 'iii.2.(' + (formula[1] or formula[2]) + ')'
    topics = {
        "łojasiewicz": "iii.2.57",
        "lojasiewicz": "iii.2.57",
        "łojasiewicz gradient inequality": "iii.2.57",
        "lojasiewicz gradient inequality": "iii.2.57",
        "gradient inequality": "iii.2.57",
        "勾配不等式": "iii.2.57",
        "fornæss-narasimhan": "iii.2.88",
        "fornaess-narasimhan": "iii.2.88",
        "fornæss narasimhan": "iii.2.88",
        "fornaess narasimhan": "iii.2.88",
        "fornæss": "iii.2.88",
        "fornaess": "iii.2.88",
        "正則円板判定": "iii.2.88",
        "円板判定": "iii.2.88",
        "holomorphic disk criterion": "iii.2.88",
        "disk criterion": "iii.2.88",
        "積分カレント": "iii.2.96",
        "integration current": "iii.2.96",
        "current of integration": "iii.2.96",
        "koebe": "iii.2.176",
        "koebe uniformization": "iii.2.176",
        "koebe uniformization theorem": "iii.2.176",
        "一意化": "iii.2.176",
        "一意化定理": "iii.2.176",
        "uniformization": "iii.2.176",
        "uniformization theorem": "iii.2.176",
        "universal covering": "iii.2.178",
        "普遍被覆": "iii.2.178",
        "integration currents": "iii.2.96",
        "currents of integration": "iii.2.96",
        "閉積分カレント": "iii.2.96",
        "divisor current": "iii.2.98",
        "divisor currents": "iii.2.98",
        "integration current of a divisor": "iii.2.98",
        "weil divisor current": "iii.2.98",
        "因子の積分カレント": "iii.2.98",
        "因子カレント": "iii.2.98",
        "weil 因子の積分カレント": "iii.2.98",
        "lelong-poincaré": "iii.2.99",
        "lelong-poincare": "iii.2.99",
        "poincaré-lelong": "iii.2.99",
        "poincare-lelong": "iii.2.99",
        "lelong poincaré": "iii.2.99",
        "lelong poincare": "iii.2.99",
        "poincaré lelong": "iii.2.99",
        "poincare lelong": "iii.2.99",
        "ルロン・ポアンカレ": "iii.2.99",
        "ルロン-ポアンカレ": "iii.2.99",
        "ポアンカレ・ルロン": "iii.2.99",
        "ポアンカレ-ルロン": "iii.2.99",
        "lelong-poincaré formula": "iii.2.99",
        "lelong-poincaré の公式": "iii.2.99",
        "lelong-poincaréの公式": "iii.2.99",
        "lelong-poincare formula": "iii.2.99",
        "lelong-poincare の公式": "iii.2.99",
        "lelong-poincareの公式": "iii.2.99",
        "poincaré-lelong formula": "iii.2.99",
        "poincaré-lelong の公式": "iii.2.99",
        "poincaré-lelongの公式": "iii.2.99",
        "poincare-lelong formula": "iii.2.99",
        "poincare-lelong の公式": "iii.2.99",
        "poincare-lelongの公式": "iii.2.99",
        "lelong poincaré formula": "iii.2.99",
        "lelong poincaré の公式": "iii.2.99",
        "lelong poincaréの公式": "iii.2.99",
        "lelong poincare formula": "iii.2.99",
        "lelong poincare の公式": "iii.2.99",
        "lelong poincareの公式": "iii.2.99",
        "poincaré lelong formula": "iii.2.99",
        "poincaré lelong の公式": "iii.2.99",
        "poincaré lelongの公式": "iii.2.99",
        "poincare lelong formula": "iii.2.99",
        "poincare lelong の公式": "iii.2.99",
        "poincare lelongの公式": "iii.2.99",
        "ルロン・ポアンカレ formula": "iii.2.99",
        "ルロン・ポアンカレ の公式": "iii.2.99",
        "ルロン・ポアンカレの公式": "iii.2.99",
        "ルロン-ポアンカレ formula": "iii.2.99",
        "ルロン-ポアンカレ の公式": "iii.2.99",
        "ルロン-ポアンカレの公式": "iii.2.99",
        "ポアンカレ・ルロン formula": "iii.2.99",
        "ポアンカレ・ルロン の公式": "iii.2.99",
        "ポアンカレ・ルロンの公式": "iii.2.99",
        "ポアンカレ-ルロン formula": "iii.2.99",
        "ポアンカレ-ルロン の公式": "iii.2.99",
        "ポアンカレ-ルロンの公式": "iii.2.99",
        "siu": "iii.2.103",
        "siu decomposition": "iii.2.103",
        "siu decomposition theorem": "iii.2.103",
        "siu 分解": "iii.2.103",
        "siu分解": "iii.2.103",
        "siu の分解": "iii.2.103",
        "siuの分解": "iii.2.103",
        "siu の分解定理": "iii.2.103",
        "siuの分解定理": "iii.2.103",
        "siu の上位集合": "iii.2.103",
        "first chern class of a divisor": "iii.2.139",
        "real first chern class of a divisor": "iii.2.139",
        "divisor class and current": "iii.2.139",
        "因子の第一 chern 類": "iii.2.139",
        "因子の第一chern類": "iii.2.139",
        "因子の実第一 chern 類": "iii.2.139",
        "因子の実第一chern類": "iii.2.139",
        "因子の第一チャーン類": "iii.2.139",
        "mittag-leffler": "iii.2.179",
        "mittag leffler": "iii.2.179",
        "mittag-leffler theorem": "iii.2.179",
        "mittag-leffler の定理": "iii.2.179",
        "mittag-lefflerの定理": "iii.2.179",
        "good stein cover": "iii.2.180",
        "good stein covers": "iii.2.180",
        "stein 被覆": "iii.2.180",
        "良い stein 被覆": "iii.2.180",
        "可縮な stein 被覆": "iii.2.180",
        "uv=0": "iii.2.180",
        "uv = 0": "iii.2.180",
        "principalization": "iii.2.71",
        "principalisation": "iii.2.71",
        "local principalization": "iii.2.71",
        "principalization of ideals": "iii.2.71",
        "principalization on surfaces": "iii.2.71",
        "surface principalization": "iii.2.71",
        "surface principalisation": "iii.2.71",
        "principalization on a surface": "iii.2.71",
        "log resolution on surfaces": "iii.2.71",
        "surface log resolution": "iii.2.71",
        "log resolution": "iii.2.71",
        "主化": "iii.2.71",
        "局所主化": "iii.2.71",
        "曲面の主化": "iii.2.71",
        "曲面の主化定理": "iii.2.71",
        "曲面での主化": "iii.2.71",
        "曲面上の主化": "iii.2.71",
        "曲面上のイデアルの主化": "iii.2.71",
        "曲面の対数解消": "iii.2.71",
        "イデアルの主化": "iii.2.71",
        "対数解消": "iii.2.71",
        "resolution of singularities": "iii.2.72",
        "desingularization": "iii.2.72",
        "resolution of curves": "iii.2.72",
        "curve resolution": "iii.2.72",
        "resolution of singular curves": "iii.2.72",
        "resolution of reduced curves": "iii.2.72",
        "normalization tower": "iii.2.72",
        "normalization by blowups": "iii.2.72",
        "normalization of reduced curves": "iii.2.72",
        "resolution tower": "iii.2.72",
        "特異点解消": "iii.2.72",
        "特異点の解消": "iii.2.72",
        "曲線の解消": "iii.2.72",
        "被約曲線の解消": "iii.2.72",
        "曲線の特異点解消": "iii.2.72",
        "曲線の正規化": "iii.2.72",
        "被約曲線の正規化": "iii.2.72",
        "正規化の分解": "iii.2.72",
        "点ブローアップ": "iii.2.72",
        "解消塔": "iii.2.72",
        "restriction of currents": "iii.2.100",
        "restriction of positive currents": "iii.2.100",
        "pullback of currents": "iii.2.100",
        "pullback of positive currents": "iii.2.100",
        "restriction to a singular analytic subset": "iii.2.100",
        "induced volume": "iii.2.100",
        "induced volume on the regular locus": "iii.2.100",
        "local potentials": "iii.2.100",
        "カレントの制限": "iii.2.100",
        "カレントの引き戻し": "iii.2.100",
        "正閉カレントの制限": "iii.2.100",
        "正閉カレントの引き戻し": "iii.2.100",
        "特異集合への制限": "iii.2.100",
        "特異解析集合への制限": "iii.2.100",
        "誘導体積": "iii.2.100",
        "正則部分の誘導体積": "iii.2.100",
        "局所ポテンシャル": "iii.2.100",
        "stein good cover": "iii.2.180",
        "good stein basis": "iii.2.180",
        "good stein bases": "iii.2.180",
        "good stein refinements": "iii.2.180",
        "good stein cover of singular spaces": "iii.2.180",
        "isolated singularities and stein covers": "iii.2.180",
        "good stein covers of curves": "iii.2.180",
        "良いstein被覆": "iii.2.180",
        "良いstein 被覆": "iii.2.180",
        "良い stein被覆": "iii.2.180",
        "良い stein 開基": "iii.2.180",
        "良いstein開基": "iii.2.180",
        "stein 開基": "iii.2.180",
        "良い stein 被覆の細分": "iii.2.180",
        "可縮なstein被覆": "iii.2.180",
        "孤立特異点の stein 被覆": "iii.2.180",
        "非被約曲線の stein 被覆": "iii.2.180"
    }
    lecture = json.loads((ROOT/'docs/lecture-index.json').read_text(encoding='utf-8'))
    # Preserve established priorities, including III.2.204 for the broad Ueda query.
    aliases = {}
    for code in labels:
        if not code.startswith(('III.3.', 'IV.', 'V.')):
            continue
        headings = [labels[code], english[code], *lecture['keywords'].get(code, [])]
        for alias in headings:
            aliases.setdefault(normalized(alias), set()).add(code.casefold())
    for alias, ids in aliases.items():
        if len(ids) == 1:
            topics.setdefault(alias, next(iter(ids)))
    for item in ueda:
        if item['id'] in ('IV.8.13', 'V.4.6'):
            for alias in item['topics']:
                topics[normalized(alias)] = item['id'].casefold()
    topics.update({'ueda': 'iii.2.204', '上田': 'iii.2.204'})
    pins = {normalized(q): (p['id'].casefold(), p['declaration'])
            for p in lecture['suspensionPins'] + lecture['resolutionPins'] for q in p['queries']}
    topics.update({q: target[0] for q, target in pins.items()})
    key = plain_name(query)
    siegel = bool(re.fullmatch(
        r'(?:(?:siegel|ジーゲル|ジーゲル氏)(?:の)?(?:type)?(?:majorant(?:theorem)?|優収束(?:定理)?|majorantseries)?'
        r'|優収束(?:定理)?|majoranttheorem|siegelmajorant\.theorem_ii_1_1(?:_exists)?)', key))
    declaration = None
    if args.lean and query in pins:
        query, declaration = pins[query]
    elif args.lean:
        # A fully qualified name or a unique short name selects the requested
        # declaration, including the existence version of Theorem II.1.1.
        matches_by_name = [(row['id'], name) for row in rows
                           if (packaged(row['id']) or row.get('retired')) and row['id'] in english
                           for name in row['lean_declarations']
                           if query in (normalized(name), normalized(name.rsplit('.', 1)[-1]))]
        if matches_by_name and len({name for _, name in matches_by_name}) == 1:
            number, declaration = matches_by_name[0]
            query = number.casefold()
        else:
            query = 'ii.1.1' if siegel else topics.get(query, query)
    numbered = bool(re.match(r'^(?:i{1,3}|iv|v|a)\.', query))
    # Exact Lean lookups use the catalog directly. References never supply code.
    keywords = {}
    if (not args.lean or args.status in ('external', 'notes')
            or re.match(r'^(?:ii\.1\.|iii\.3\.|iv\.|v\.|a\.)', query)):
        keywords = add_references(rows, labels, english)
    # Exact lookup also supports the identifiers in the Chapter III supplement.
    if re.fullmatch(r'iii\.[12]\.(?:\([0-9]+\)|p[0-9]+)', query):
        extra = json.loads((ROOT/'docs/chapter-iii-supplement.json').read_text(encoding='utf-8'))
        api = {x['name']: x for x in json.loads((ROOT/'docs/api.json').read_text(encoding='utf-8'))}
        for key, part in extra.items():
            if key.casefold() == query:
                labels[key], english[key] = part['ja'], part['en']
                rows.append(dict(part, id=key, chapter='III', kind='Supplement',
                                 title='', scope=part.get('scope_en', part['scope_ja']), remaining=part.get('remaining', ''),
                                 mathlib_basis=[], lean_locations=[api[n] for n in part['lean_declarations']]))
    if query and not numbered:
        for item in json.loads((ROOT/'docs/oka-selected.json').read_text(encoding='utf-8')):
            labels[item['id']], english[item['id']] = item['ja'], item['en']
            rows.append(item)
        extra = json.loads((ROOT/'docs/riemann-supplement.json').read_text(encoding='utf-8'))
        api = {x['name']: x for x in json.loads((ROOT/'docs/api.json').read_text(encoding='utf-8'))}
        labels[extra['id']], english[extra['id']] = extra['ja'], extra['en']
        rows.append(dict(extra, lean_locations=[api[n] for n in extra['lean_declarations']]))
    exact = [r for r in rows if r['id'].casefold() == query]
    if query == 'riemann' and not args.lean:
        exact = []
    def matches(row):
        number = row['id']
        if number.casefold() == topics.get(query) or (siegel and number == 'II.1.1'):
            return True
        if not numbered and packaged(number) and number in english and any(
                query in normalized(loc['module']) for loc in row['lean_locations']):
            return True
        titles = (row['title'], labels.get(number, ''), english.get(number, ''))
        if not numbered and len(key) > 1 and any(
                key in plain_name(t) for t in (*titles, *keywords.get(number, ()))):
            return True
        return query in normalized(' '.join([number, *titles, row['scope'], row.get('scope_ja', ''),
                                              *row['mathlib_basis'], *row['lean_declarations']]))

    found = exact or [r for r in rows if matches(r)]
    if args.status:
        field = 'lecture_status' if args.status in ('external', 'notes') else 'status'
        found = [r for r in found if r.get(field) == args.status]
    # Keep number ranges in book order. For a topic, show usable Lean entries
    # before inventory-only matches, e.g. III.2.169 before III.2.158 for Grauert.
    if query and not exact and not numbered:
        def rank(row):
            names = row['lean_declarations']
            heading = ' '.join([row['title'], labels.get(row['id'], ''), english.get(row['id'], '')])
            first = {'grauert': 'III.2.169', 'ueda': 'III.2.204',
                     '上田': 'III.2.204', 'kodaira': 'III.2.136', '小平': 'III.2.136',
                     'ohsawa': 'III.2.192', '大沢': 'III.2.192', 'nemirovski': 'III.2.191',
                     'serre duality': 'III.2.132', 'nadel': 'III.2.135',
                     'anns.chapteriii.metricregularization.nadel': 'III.2.135'}
            return (siegel and row['id'] != 'II.1.1', not names, row['id'] != first.get(query) and row['id'].casefold() != topics.get(query), not any(normalized(n) == query for n in names),
                    query not in normalized(heading))
        found.sort(key=rank)
    if args.lean:
        if not exact or len(found) != 1:
            parser.error('--lean needs one matching ANNS number, e.g. I.8.49 or I.Ex.1')
        row = found[0]
        if row.get('lecture_status') and not row['lean_declarations']:
            parser.error(f"{row['id']} has no Lean declarations in this package. See {row['pdf_url']}")
        preferred = json.loads((ROOT/'docs/entrypoints.json').read_text(encoding='utf-8'))
        by_name = {x['name']: x for x in row['lean_locations']}
        names = [declaration] if declaration else preferred.get(row['id'], list(by_name))
        if estimate:
            names = ['ANNS.ChapterIII.MetricRegularization.estimate_187']
        if row['chapter'] == 'supplement':
            names = names[:1]
        if not names:
            parser.error(f"{row['id']} has no Lean declarations in this package")
        if args.all or args.match:
            names = list(dict.fromkeys([*names, *by_name]))
        if args.match:
            part = args.match.casefold().strip()
            names = [n for n in names if part in n.casefold() or part in by_name[n]['module'].casefold()]
            # Prefer a whole declaration or suffix over partial and module matches.
            names.sort(key=lambda n: (not ('.'+n).casefold().endswith('.'+part), part not in n.casefold()))
            if not names:
                parser.error(f"{row['id']} has no declaration or module matching {args.match!r}")
        names = names[:args.limit]
        for module in dict.fromkeys(by_name[name]['module'] for name in names):
            print('import ' + module)
        print(f"\n-- ANNS {row['id']} [{status_label(row['status'])}]")
        if row['external_inputs']:
            for key in row['external_inputs']:
                print(f'-- Assumption for the general statement documented in docs/ASSUMPTIONS.md#{key}')
            for line in row['scope'].splitlines():
                print('-- ' + line)
        if row['remaining']:
            for line in row['remaining'].splitlines():
                print('-- Remaining work: ' + line)
        if row['id'] == 'III.2.72':
            print('-- The ordered theorem uses a locally finite sequence indexed by rational numbers.')
            print('-- 局所有限な順序付き解消を構成します。全体を自然数順にする旧条件は反証済みです。')
        for name in names:
            if name in row.get('retired', []):
                print('-- [refuted premise] DesingularizationInput is false. No geometric conclusion follows here.')
                print('-- 反証済みの前提。旧入力 DesingularizationInput による幾何的結論は得られません。')
            print('#check ' + name)
    elif args.json:
        print(json.dumps(found, ensure_ascii=False, indent=2))
    else:
        for row in found:
            label = row.get('display_id', f'{row["kind"]} {row["id"]}')
            source = 'docs/OKA_INDEX.md' if row['chapter'] == 'Oka' else 'docs/RIEMANN.md' if row['chapter'] == 'supplement' else (
                f'ANNS p.{row["printed_page"]} / PDF {row["pdf_page"]}')
            print(f'{label}  [{status_label(row["status"])}]  {source}')
            if row.get('pdf_url'):
                print('  ' + row['pdf_url'])
            if row['id'] in labels:
                print('  '+english[row['id']]+' / '+labels[row['id']])
            if row['title'] and row['chapter'] not in ('Oka', 'supplement'):
                print('  '+row['title'])
            if solution := row.get('appendix_solution'):
                print(f'  Appendix: p.{solution["printed_page"]} / PDF {solution["pdf_page"]}')
            if row.get('retired'):
                print('  The legacy variants require the refuted DesingularizationInput. See docs/RESOLUTION.md.')
                print('  旧入力による含意は幾何的結論を与えません。docs/RESOLUTION.ja.md を参照してください。')
            if row['scope']:
                print('  '+row['scope'])
            for module in dict.fromkeys(x['module'] for x in row['lean_locations']):
                print(f'  import {module}')
            for location in row['lean_locations']:
                if location['name'] in row.get('retired', []):
                    print('  [refuted premise] 反証済みの前提')
                print(f'  #check {location["name"]}  ({location["file"]}:{location["line"]})')
            if row['remaining']:
                print('  REMAINING: '+row['remaining'])
            if row['status'] == 'pending-verification':
                print('  NOT VERIFIED: do not cite this entry as a checked Lean proof yet.')
            if row['status'] in {'not-started', 'external-project', 'notes', 'external'}:
                print('  No proof is exported for this item by this package.')
            else:
                print('  external mathematical inputs: '+(', '.join(row['external_inputs']) or 'none'))
            print()
    return 0 if found else 1


if __name__ == '__main__':
    sys.exit(main())
