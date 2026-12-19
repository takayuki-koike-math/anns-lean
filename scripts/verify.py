#!/usr/bin/env python3
"""Check metadata, build Lean, check public examples, and audit transitive axiom use."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'scripts'))
from build_index import products, without_comments_and_strings
from search_index import render


def metadata_checks():
    for relative, expected in products().items():
        path = ROOT/relative
        if not path.exists() or path.read_text(encoding='utf-8') != expected:
            raise ValueError(f'Stale generated file: {relative}; run scripts/build_index.py')
    if (ROOT/'docs/search.html').read_text(encoding='utf-8') != render():
        raise ValueError('Stale search page. Run scripts/search_index.py')
    rows = {row['id']: row for row in json.loads((ROOT/'docs/catalog.json').read_text(encoding='utf-8'))}
    entries = json.loads((ROOT/'docs/entrypoints.json').read_text(encoding='utf-8'))
    for item, names in entries.items():
        if (item not in rows or not names or len(set(names)) != len(names)
                or not set(names).issubset(rows[item]['lean_declarations'])):
            raise ValueError(f'Stale or duplicate Lean entry points for {item}')
    # Exercise the same filters as the README on the exact release catalog.
    def lookup(item, *options):
        out = subprocess.check_output([sys.executable, 'scripts/lookup.py', item, '--lean', *options],
                                      cwd=ROOT, encoding='utf-8')
        return [s[7:] for s in out.splitlines() if s.startswith('#check ')]
    for item in ('I.8.53', 'II.3.65', 'II.3.73', 'II.Ex.2', 'III.1.5', 'III.1.18', 'III.1.25', 'III.1.28', 'III.1.37', 'III.1.41', 'III.1.44',
                 'III.2.1', 'III.2.8', 'III.2.12', 'III.2.15', 'III.2.19', 'III.2.22', 'III.2.25', 'III.2.26',
                 'III.2.27', 'III.2.37', 'III.2.43', 'III.2.52', 'III.2.55', 'III.2.56', 'III.2.57',
                 'III.2.64', 'III.2.65', 'III.2.66', 'III.2.67', 'III.2.68', 'III.2.69', 'III.2.70', 'III.2.71', 'III.2.72',
                 *(f'III.2.{n}' for n in (*range(73, 122), *range(123, 127), 157, 162, 163, 164, 165, 169, 174))):
        if lookup(item, '--limit', '3') != entries[item][:3]:
            raise ValueError(f'Wrong order for selected citations of {item}')
        items = lookup(item, '--all')
        if len(items) != len(set(items)) or set(items) != set(rows[item]['lean_declarations']):
            raise ValueError(f'Incomplete --all result for {item}')
    if lookup('II.3.73', '--match', 'FORMULA73_REPRESENTATIVE', '--limit', '1') != [
            'ANNS.ChapterII.LocalDeRham.Supported.formula73_representative']:
        raise ValueError('Filtering declarations by suffix failed')
    for topic, first in [('Grauert', 'III.2.169'), ('岡の第二連接定理', 'III.2.163')]:
        hits = json.loads(subprocess.check_output([sys.executable, 'scripts/lookup.py', topic, '--json'],
                                                 cwd=ROOT, encoding='utf-8'))
        if not hits or hits[0]['id'] != first:
            raise ValueError(f'Wrong first match for {topic}')
    # Chapter III depends on a fixed subset of the independently importable Oka library.
    provenance = json.loads((ROOT/'docs/CHAPTER_III_SOURCES.json').read_text(encoding='utf-8'))
    oka = json.loads((ROOT/'docs/OKA_SOURCES.json').read_text(encoding='utf-8'))
    implementations = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in (ROOT/'Oka').rglob('*.lean')}
    if (oka['oka_version'] != '0.1135.0' or oka['root_module'] != 'Oka.lean'
            or hashlib.sha256((ROOT/'Oka.lean').read_bytes()).hexdigest() != oka['root_sha256']
            or len(implementations) != oka['module_count'] or implementations != oka['oka_sources']):
        raise ValueError('Oka sources or root module do not match the recorded Oka snapshot')

    def imports(path, public_only=False):
        text = without_comments_and_strings(path.read_text(encoding='utf-8'))
        prefix = r'public ' if public_only else r'(?:public )?'
        return set(re.findall(r'^' + prefix + r'import (Oka\.[\w.]+)', text, re.M))

    def closure(roots, public_only=False):
        seen, pending = {}, list(roots)
        while pending:
            name = pending.pop()
            path = name.replace('.', '/') + '.lean'
            if path not in implementations:
                raise ValueError(f'Missing Oka module {name}')
            if path not in seen:
                seen[path] = implementations[path]
                pending.extend(imports(ROOT/path, public_only))
        return seen

    start = set().union(*(imports(path) for path in (ROOT/'ANNS/ChapterIII').rglob('*.lean')))
    if sorted(start) != provenance['direct_imports'] or closure(start) != provenance['oka_sources']:
        raise ValueError('Chapter III imports or transitive Oka dependencies have changed')
    public = imports(ROOT/'Oka.lean', public_only=True)
    if (sorted(public) != oka['direct_imports'] or len(public) != oka['direct_import_count']
            or closure(public, public_only=True) != implementations):
        raise ValueError('The public import closure of Oka.lean does not cover the Oka snapshot')
    chapter = {item for item in entries if item.startswith('III.')}
    if set(provenance['entries']) != chapter or chapter != (
            {f'III.1.{n}' for n in range(1, 46)} | {f'III.2.{n}' for n in [*range(1, 122), *range(123, 127), 157, 162, 163, 164, 165, 169, 174]}):
        raise ValueError('Chapter III coverage is out of sync')
    declared = [name for item in chapter for name in rows[item]['lean_declarations']]
    sample = (ROOT/'Verification/Catalog.lean').read_text(encoding='utf-8')
    supplements = json.loads((ROOT/'docs/chapter-iii-supplement.json').read_text(encoding='utf-8'))
    expected = {f'III.1.({n})' for n in range(120, 136)} | {f'III.1.P{p}' for p in (363, 365, 369, 371, 373)}
    expected.update(f'III.2.({n})' for n in [*range(138, 187), 395])
    if set(supplements) != expected or set(provenance['supplemental_ids']) != expected:
        raise ValueError('Chapter III supplemental references are out of sync')
    extra = [name for item in supplements.values() for name in item['lean_declarations']]
    legacy = set(provenance['retained_from_053'])
    if (len(declared) != 13002 or len(set(declared)) != 12925 or len(extra) != 1350 or len(legacy) != 2
            or not legacy.issubset(rows['III.1.18']['lean_declarations'])
            or len(set(extra + declared)) != 14009
            or sorted(set(extra + declared) - legacy) != sorted(re.findall(r'^#check (\S+)', sample, re.M))):
        raise ValueError('Chapter III declaration check is out of sync')
    for key, part in supplements.items():
        if part['pdf_page'] != part['printed_page'] + 18 or lookup(key, '--all') != part['lean_declarations']:
            raise ValueError(f'Invalid supplemental lookup for {key}')
        if key != 'III.2.(164)' and (part['status'] != 'proved' or part['external_inputs']):
            raise ValueError(f'Unexpected status or assumption for {key}')
    # III.2.164 is a remark. The formula III.2.(164) belongs to the gradient inequality III.2.57.
    conditional = {
        "III.2.55": [
            "real-analytic-triangulation"
        ],
        "III.2.57": [
            "local-principal-resolution"
        ],
        "III.2.71": [
            "local-principalization"
        ],
        "III.2.72": [
            "desingularization-tower"
        ],
        "III.2.88": [
            "singular-disk-criterion"
        ],
        "III.2.96": [
            "desingularization-tower"
        ],
        "III.2.98": [
            "desingularization-tower"
        ],
        "III.2.99": [
            "desingularization-tower"
        ],
        "III.2.103": [
            "desingularization-tower",
            "siu-rational-levels"
        ],
        "III.2.113": [
            "global-regularization"
        ],
        "III.2.(164)": [
            "local-principal-resolution"
        ]
    }
    if rows['III.2.164']['status'] != 'proved' or rows['III.2.56']['status'] != 'proved':
        raise ValueError('Unexpected status for a remark in Chapter III')
    for key, premises in conditional.items():
        part = supplements[key] if key in supplements else rows[key]
        if part['status'] != 'conditional' or part['external_inputs'] != premises:
            raise ValueError(f'Missing external input for {key}')
        code = subprocess.check_output([sys.executable, 'scripts/lookup.py', key, '--lean',
                                        '--status', 'conditional', '--limit', '1'], cwd=ROOT, encoding='utf-8')
        if f'-- ANNS {key} [conditional]' not in code or any(
                'docs/ASSUMPTIONS.md#'+premise not in code for premise in premises):
            raise ValueError(f'Conditional lookup failed for {key}')
    print(f"OKA_OK: {len(public)} public imports, {len(implementations)} modules. "
          f"Chapter III uses {len(start)} direct imports, {len(provenance['oka_sources'])} modules, "
          f"{len(set(declared))} distinct declarations and {len(extra)} supplemental declarations.")
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide)\b')
    lean_files = [ROOT/'ANNS.lean', ROOT/'Oka.lean', *sorted((ROOT/'Oka').rglob('*.lean')), *sorted((ROOT/'ANNS').rglob('*.lean')),
                  *sorted((ROOT/'Examples').rglob('*.lean'))]
    for path in lean_files:
        code = without_comments_and_strings(path.read_text(encoding='utf-8'))
        if match := forbidden.search(code):
            line = code[:match.start()].count('\n')+1
            raise ValueError(f'Forbidden proof shortcut {match.group()} in {path.relative_to(ROOT)}:{line}')
    config = tomllib.loads((ROOT/'lakefile.toml').read_text(encoding='utf-8'))
    manifest = json.loads((ROOT/'lake-manifest.json').read_text(encoding='utf-8'))
    requirement = next(x for x in config['require'] if x['name'] == 'mathlib')
    locked = next(x for x in manifest['packages'] if x['name'] == 'mathlib')
    if not re.fullmatch(r'[0-9a-f]{40}', requirement['rev']) or requirement['rev'] != locked['rev']:
        raise ValueError('mathlib must use the same immutable revision in config and manifest')
    registry = json.loads((ROOT/'docs/external-inputs.json').read_text(encoding='utf-8'))
    # products() validates input provenance and the exact dependent catalog entries.
    # Explicit theorem parameters are not global axioms; keep the kernel audit unchanged.
    if registry['inputs']:
        print('EXTERNAL_INPUTS: '+', '.join(item['id']+' -> '+', '.join(item['used_by'])
              for item in registry['inputs']))
    refs = json.loads((ROOT/'docs/references.json').read_text(encoding='utf-8'))
    keys = [r['key'] for r in refs]
    if len(keys) != 195 or len(set(keys)) != 195:
        raise ValueError('Expected 195 unique ANNS bibliography entries')
    print(f'METADATA_OK: {len(lean_files)} Lean source/example files; catalog current; dependencies pinned.')


def run(command):
    result = subprocess.run(command, cwd=ROOT, text=True, encoding='utf-8',
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout)
        raise SystemExit(result.returncode)
    return result.stdout


def main():
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--metadata-only', action='store_true')
    parser.add_argument('--skip-build', action='store_true', help='use only after a successful build')
    parser.add_argument('--jobs', type=int, default=1, help='concurrent Lean checks after the build')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    metadata_checks()
    if args.metadata_only:
        return
    logs = ROOT/'Verification/local'
    logs.mkdir(parents=True, exist_ok=True)
    if not args.skip_build:
        output = run(['lake', 'build', '--wfail'])
        (logs/'build.log').write_text(output, encoding='utf-8')
        print('BUILD_OK')
    checks = ['Verification/OkaSelected.lean', 'Verification/CheckTriangulation.lean', 'Verification/CatalogCheck.lean', 'Verification/ChapterICheck.lean',
              'Verification/ChapterIICheck.lean', 'Verification/ChapterIIICheck.lean',
              'Verification/Integration.lean', 'Verification/Catalog.lean']
    checks += [p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'Verification').glob('*Audit.lean'))
               if p.name != 'AxiomAudit.lean']
    checks += [p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'Examples').glob('*.lean'))]
    checks += ['Verification/AxiomAudit.lean']
    def typecheck(name):
        return run(['lake', 'env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true', name])

    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for name, output in zip(checks, pool.map(typecheck, checks)):
            (logs/(Path(name).stem+'.log')).write_text(output, encoding='utf-8')
            if name.endswith('AxiomAudit.lean'):
                match = re.search(r'AUDIT_OK: (\d+) ANNS declarations; no additional axioms', output)
                if not match or int(match.group(1)) < 1:
                    raise ValueError('Axiom audit did not report success')
                print(match.group(0))
                oka = re.search(r'OKA_AUDIT_OK: (\d+) Oka declarations; no additional axioms', output)
                if not oka or int(oka.group(1)) < 1:
                    raise ValueError('Oka axiom audit did not report success')
                print(oka.group(0))
            elif name.endswith('ClosureAudit.lean'):
                # The graph also traverses the sibling constructor Points.above.
                # Compare the entire discrepancy, including the two axiom sets.
                known = ('DIFFERENCE ANNS.ChapterIII.ComplexGeometry.PointBlowup.Points.outside '
                         'standard [] graph [propext, Classical.choice, Quot.sound]')
                differences = re.findall(r'^DIFFERENCE .*?\bgraph \[.*?\]', output, re.M | re.S)
                if (not re.search(r'^CLOSURE_OK .*differences=1$', output, re.M)
                        or output.count('DIFFERENCE ') != 1
                        or [' '.join(d.split()) for d in differences] != [known]
                        or 'ALLOWED_ONLY [propext, Classical.choice, Quot.sound]' not in ' '.join(output.split())):
                    raise ValueError('Chapter III axiom dependency comparison failed')
                print(f'CHECK_OK: {name}')
            elif name.endswith('Audit.lean'):
                if 'SOURCE_OK ' not in output:
                    raise ValueError(f'No source dependencies reported for {name}')
                print(f'CHECK_OK: {name}')
            else:
                print(f'CHECK_OK: {name}')
    print('VERIFIED: build, public API, examples, metadata, and axiom allowlist.')


if __name__ == '__main__':
    main()
