#!/usr/bin/env python3
"""Find Lean entry points by ANNS number, title, or declaration name; no dependencies."""
from pathlib import Path
import argparse
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


from build_index import status_label


def main():
    # JSON and mathematical symbols must also work when Windows redirects stdout.
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('query', nargs='?', default='')
    parser.add_argument('--status', choices=['proved', 'conditional', 'partial', 'definition', 'external-project', 'not-started', 'pending-verification'])
    output = parser.add_mutually_exclusive_group()
    output.add_argument('--json', action='store_true')
    output.add_argument('--lean', action='store_true',
                        help='emit import and #check lines for an exact number, selecting key APIs where available')
    args = parser.parse_args()
    rows = json.loads((ROOT/'docs/catalog.json').read_text(encoding='utf-8'))
    labels = json.loads((ROOT/'docs/chapter-i-ja.json').read_text(encoding='utf-8'))
    english = json.loads((ROOT/'docs/chapter-i-en.json').read_text(encoding='utf-8'))
    query = args.query.casefold().strip().removeprefix('anns ').rstrip('.')
    query = re.sub(r'^(?:mini[ -]exercise|lemma|theorem|remark|corollary|example|definition|proposition)\s+(?=i{1,3}\.)', '', query)
    match = re.fullmatch(r'exercise\s+(i{1,3})\.(\d+)', query)
    if match:
        query = f'{match[1]}.ex.{match[2]}'
    exact = [r for r in rows if r['id'].casefold() == query]
    found = exact or [r for r in rows if query in ' '.join([r['id'], r['title'], labels.get(r['id'], ''), english.get(r['id'], ''), r['scope'], *r['mathlib_basis'], *r['lean_declarations']]).casefold()]
    if args.status:
        found = [r for r in found if r['status'] == args.status]
    if args.lean:
        if not exact or len(found) != 1:
            parser.error('--lean needs one matching ANNS number, e.g. I.8.49 or I.Ex.1')
        row = found[0]
        preferred = json.loads((ROOT/'docs/entrypoints.json').read_text(encoding='utf-8'))
        by_name = {x['name']: x for x in row['lean_locations']}
        names = preferred.get(row['id'], list(by_name))
        if not names:
            parser.error(f"{row['id']} has no Lean declarations in this package")
        for module in dict.fromkeys(by_name[name]['module'] for name in names):
            print('import ' + module)
        print(f"\n-- ANNS {row['id']} [{status_label(row['status'])}]")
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
            print(f'{label}  [{status_label(row["status"])}]  ANNS p.{row["printed_page"]} / PDF {row["pdf_page"]}')
            if row['id'] in labels:
                print('  '+english[row['id']]+' / '+labels[row['id']])
            if row['title']:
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
