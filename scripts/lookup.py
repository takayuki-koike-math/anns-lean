#!/usr/bin/env python3
"""Find Lean entry points by ANNS number, title, or declaration name; no dependencies."""
from pathlib import Path
import argparse
import json
import re
import sys
import unicodedata

from build_index import status_label

ROOT = Path(__file__).resolve().parents[1]


def main():
    # JSON and mathematical symbols must also work when Windows redirects stdout.
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('query', nargs='?', default='')
    parser.add_argument('--status', choices=['proved', 'mathematics', 'conditional', 'partial', 'definition', 'external-project', 'not-started', 'pending-verification'])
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
    def normalized(text):
        return re.sub(r'[‐‑‒–−]', '-', unicodedata.normalize('NFKC', text).casefold())

    query = normalized(args.query).strip().removeprefix('anns ').rstrip('.')
    query = re.sub(r'^(?:mini[ -]exercise|lemma|theorem|remark|corollary|example|definition|proposition|定理|命題|例|系|補題|定義|小演習|注意)\s*(?=i{1,3}\.)', '', query)
    match = re.fullmatch(r'(?:exercise|章末問題)\s*(i{1,3})\.(\d+)', query)
    if match:
        query = f'{match[1]}.ex.{match[2]}'
    # Exact lookup also supports the identifiers in the Chapter III supplement.
    if re.fullmatch(r'iii\.[12]\.(?:\([0-9]+\)|p[0-9]+)', query):
        extra = json.loads((ROOT/'docs/chapter-iii-supplement.json').read_text(encoding='utf-8'))
        api = {x['name']: x for x in json.loads((ROOT/'docs/api.json').read_text(encoding='utf-8'))}
        for key, part in extra.items():
            if key.casefold() == query:
                labels[key], english[key] = part['ja'], part['en']
                rows.append(dict(**part, id=key, chapter='III', kind='Supplement',
                                 title='', scope=part.get('scope_en', part['scope_ja']), remaining='',
                                 mathlib_basis=[], lean_locations=[api[n] for n in part['lean_declarations']]))
    if query and not re.match(r'^i{1,3}\.', query):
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
    found = exact or [r for r in rows if query in normalized(' '.join([r['id'], r['title'], labels.get(r['id'], ''), english.get(r['id'], ''), r['scope'], r.get('scope_ja', ''), *r['mathlib_basis'], *r['lean_declarations']]))]
    if args.status:
        found = [r for r in found if r['status'] == args.status]
    # Keep number ranges in book order. For a topic, show usable Lean entries
    # before inventory-only matches, e.g. III.2.169 before III.2.158 for Grauert.
    if query and not exact and not re.match(r'^i{1,3}\.', query):
        def rank(row):
            names = row['lean_declarations']
            heading = ' '.join([row['title'], labels.get(row['id'], ''), english.get(row['id'], '')])
            return (not names, not any(normalized(n) == query for n in names),
                    query not in normalized(heading))
        found.sort(key=rank)
    if args.lean:
        if not exact or len(found) != 1:
            parser.error('--lean needs one matching ANNS number, e.g. I.8.49 or I.Ex.1')
        row = found[0]
        preferred = json.loads((ROOT/'docs/entrypoints.json').read_text(encoding='utf-8'))
        by_name = {x['name']: x for x in row['lean_locations']}
        names = preferred.get(row['id'], list(by_name))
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
                print(f'-- Assumption documented in docs/ASSUMPTIONS.md#{key}')
            for line in row['scope'].splitlines():
                print('-- ' + line)
        if row['remaining']:
            for line in row['remaining'].splitlines():
                print('-- Remaining work: ' + line)
        for name in names:
            print('#check ' + name)
    elif args.json:
        print(json.dumps(found, ensure_ascii=False, indent=2))
    else:
        for row in found:
            label = row.get('display_id', f'{row["kind"]} {row["id"]}')
            source = 'docs/OKA_INDEX.md' if row['chapter'] == 'Oka' else 'docs/RIEMANN.md' if row['chapter'] == 'supplement' else (
                f'ANNS p.{row["printed_page"]} / PDF {row["pdf_page"]}')
            print(f'{label}  [{status_label(row["status"])}]  {source}')
            if row['id'] in labels:
                print('  '+english[row['id']]+' / '+labels[row['id']])
            if row['title'] and row['chapter'] not in ('Oka', 'supplement'):
                print('  '+row['title'])
            if solution := row.get('appendix_solution'):
                print(f'  Appendix: p.{solution["printed_page"]} / PDF {solution["pdf_page"]}')
            if row['scope']:
                print('  '+row['scope'])
            for module in dict.fromkeys(x['module'] for x in row['lean_locations']):
                print(f'  import {module}')
            for location in row['lean_locations']:
                print(f'  #check {location["name"]}  ({location["file"]}:{location["line"]})')
            if row['remaining']:
                print('  REMAINING: '+row['remaining'])
            if row['status'] == 'pending-verification':
                print('  NOT VERIFIED: do not cite this entry as a checked Lean proof yet.')
            if row['status'] in {'not-started', 'external-project'}:
                print('  No proof is exported for this item by this package.')
            else:
                print('  external mathematical inputs: '+(', '.join(row['external_inputs']) or 'none'))
            print()
    return 0 if found else 1


if __name__ == '__main__':
    sys.exit(main())
