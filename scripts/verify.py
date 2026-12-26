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


# These audits examine declarations, proof bodies, constructors, and recursor rules.
# Each tuple records the log marker, distinct roots and the number of
# named dependencies forbidden for that group.
INPUT_AUDITS = {
    'Release89BatchAudit.lean': ('RELEASE89_INPUT_FREE', 2165, 3),
    'Release88BatchAudit.lean': ('RELEASE88_INPUT_FREE', 3763, 3),
    'Release87BatchAudit.lean': ('RELEASE87_INPUT_FREE', 813, 3),
    'Release86BatchAudit.lean': ('RELEASE86_INPUT_FREE', 180, 3),
    'Release85BatchAudit.lean': ('RELEASE85_INPUT_FREE', 120, 3),
    'Release84BatchAudit.lean': ('RELEASE84_INPUT_FREE', 337, 3),
    'Release83BatchAudit.lean': ('RELEASE83_INPUT_FREE', 655, 3),
    'Release82BatchAudit.lean': ('RELEASE82_INPUT_FREE', 888, 3),
    'Release81BatchAudit.lean': ('RELEASE81_INPUT_FREE', 3058, 3),
    'Release80BatchAudit.lean': ('RELEASE80_INPUT_FREE', 616, 3),
    'Release79BatchAudit.lean': ('RELEASE79_INPUT_FREE', 369, 3),
    'Release78GlobalAudit.lean': ('GLOBAL_PROOF_OK', 8, 3),
    'Release78InputAudit.lean': ('TARGET_INPUT_FREE', 25, 4),
    'Release78BatchAudit.lean': ('BATCH_INPUT_FREE', 1566, 2),
    'Release77InputAudit.lean': ('RELEASE77_INPUT_FREE', 2373, 3),
    'CupInputsAudit.lean': ('CUP_INPUT_FREE', 9, 3),
    'CellsAudit.lean': ('CELLS_INPUT_FREE', 6, 2),
}
PINNED_CHECKS = {
    'Release89BatchAudit.lean': '467b46a1ba94061dd6092fb5a99e08cb738e64fdb3f6b3bce482365829ffcca6',
    'Release88BatchAudit.lean': 'bd5fa1d47acf2c0c3b6a45dac22a14fd875b90c4b39ed062fae0384848e61dbd',
    'Release87BatchAudit.lean': 'a219ac832d935b9a98b217ccacd3d9edb9b1c9a8fbb3121509db8d1c18c76d71',
    'Release86BatchAudit.lean': 'e0aefee69020a10e6b8678e3e0249a0e4446ba9a50fedf69fabc2dc906be9df7',
    'Release85BatchAudit.lean': '022ca6ce34d3db4ebf6eeb19ef54d821ffdf0444f5ff602fde0a334e0e4e06df',
    'Release84BatchAudit.lean': '0eb350e3ca10e9e08dcb22296da52cead091e8c6d52e519f7f48d38e33a83830',
    'Release83BatchAudit.lean': '9fb27b809d9e7f7d62d2229a9e13b3d86f8531711ff1ae3c13cb37a69c69f9fb',
    'Release82BatchAudit.lean': '5961f923ab439bd4fe1399b9d2985e2fee6c0be7b885d6912cb0b8d9d1f596a2',
    'Release81BatchAudit.lean': 'a2dcadc8f200f2d2cb886c33ae2740086fd551f3c329640b05c80e932625bf48',
    'Release80BatchAudit.lean': '567ddeb5c661543556dff5cf6f02b6591d3898adeeb724f3dcf0fc85f4061f29',
    'Release79BatchAudit.lean': 'ed49dd4fe4ea2aeb89d738cb3d17d70ddc35f76d75a1903b0241e41edd7c1bf4',
    'Release78GlobalAudit.lean': 'f9ce35449fbd1aff7584f38d27015a5bf6c4551c52b682c8940d9c12456ad890',
    'Release78InputAudit.lean': '862e56601bb4769a21d69ed55a4866a70ccf553d021f65ea84194b44094a1910',
    'Release78BatchAudit.lean': '11c436437844692682f4cf9921fd2bfcd0b46c4f8a6545e490dcdee4ce8efbf1',
    'Release77InputAudit.lean': 'c3d8f18844822b25ad437fc707d909dab50b747cdbf28856c6e72b817e9d7e04',
    'CupInputsAudit.lean': 'a4ad425f978202d37194d9f649a1d85af644a17b110d19ad83347f485d3b2963',
    'CellsAudit.lean': 'e1a2c28c7a4144f9fb5dbf464bfbc089f8a452660dcf734823f905daeecbb11e',
    'Catalog.lean': '270feaa69983f09a4fc8ac28aff9f43758f02c83062a6cdf7668911ca351aa12',
}


def check_release_audits():
    for name, expected in PINNED_CHECKS.items():
        data = (ROOT/'Verification'/name).read_bytes().replace(b'\r\n', b'\n')
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f'Unexpected release verification file: {name}')


def metadata_checks():
    check_release_audits()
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
    # Theorem II.1.1 and its selected companion entries have importable declarations.
    siegel = {'II.1.1': 'proved', 'II.1.2': 'proved', 'II.1.3': 'proved', 'II.1.4': 'proved', 'II.1.5': 'proved', 'II.1.6': 'proved', 'II.1.7': 'proved'}
    if set(siegel) != {k for k in entries if k.startswith('II.1.')}:
        raise ValueError('The list of Siegel entries differs from this release')
    refs = json.loads((ROOT/'docs/lecture-index.json').read_text(encoding='utf-8'))['references']
    if {r['id'] for r in refs if r['id'].startswith('II.1.')} != (
            {f'II.1.{n}' for n in range(1, 8)} - set(siegel)):
        raise ValueError('Chapter II §1 lecture references differ from the catalog')
    for item, status in siegel.items():
        row = rows[item]
        if row['status'] != status or (status == 'partial' and not row['remaining']):
            raise ValueError(f'Unexpected Siegel coverage for {item}')
    main = 'SiegelMajorant.theorem_II_1_1'
    if entries['II.1.1'][0] != main or main + '_exists' not in rows['II.1.1']['lean_declarations']:
        raise ValueError('Missing designated Siegel theorem or solution existence result')
    for alias in ('Siegel', '優収束'):
        if lookup(alias, '--limit', '1') != [main]:
            raise ValueError(f'Wrong theorem for {alias}')
    if not re.search(r'^public import ANNS\.ChapterII\.Siegel\s*$',
                     without_comments_and_strings((ROOT/'ANNS.lean').read_text(encoding='utf-8')), re.M):
        raise ValueError('ANNS must export the Siegel import')
    # Only actual Lean entry points belong in the declaration checks.
    # Lecture references without declarations remain searchable separately.
    # The following four items point to the lecture notes only.
    questions = {'III.2.92': 451, 'III.2.180': 519}
    problems = {'V.3.7': 725, 'V.4.11': 740}
    notes = {**questions, **problems}
    # Keep research questions out of the declaration list, including indirect lookup.
    protected = [ref for ref in refs if ref.get('kind') in {'Question', 'Problem', 'Conjecture'}]
    expected_notes = set(notes) | {'IV.1.47', 'IV.8.16', 'V.2.4', 'V.3.1', 'V.3.3', 'V.3.8', 'V.5.10', 'V.6.1'}
    if len(protected) != len(expected_notes) or {ref['id'] for ref in protected} != expected_notes:
        raise ValueError('The list of lecture-only research questions has changed')
    for ref in protected:
        item = ref['id']
        if (ref.get('status') != 'notes' or ref.get('loc') or item in entries
                or rows.get(item, {}).get('lean_declarations') or rows.get(item, {}).get('lean_locations')):
            raise ValueError(f'Expected a lecture reference only for {item}')
    for item, page in notes.items():
        links = [r for r in refs if r['id'] == item]
        if (len(links) != 1 or links[0]['status'] != 'notes'
                or links[0]['kind'] != ('Question' if item in questions else 'Problem')
                or links[0]['loc'] or links[0]['preferred'] or item in entries
                or links[0]['page'] != page or links[0]['pdf'] != page + 18):
            raise ValueError(f'Expected a lecture reference only for {item}')
        if item in questions:
            row = rows[item]
            if (row['status'] != 'notes' or row['lean_declarations'] or row['lean_locations']
                    or row['external_inputs'] or row['printed_page'] != page or row['pdf_page'] != page + 18):
                raise ValueError(f'Unexpected coverage for {item}')
        hits = json.loads(subprocess.check_output(
            [sys.executable, 'scripts/lookup.py', item, '--json', '--status', 'notes'],
            cwd=ROOT, encoding='utf-8'))
        if (len(hits) != 1 or hits[0]['id'] != item or hits[0]['status'] != 'notes'
                or hits[0]['lean_declarations'] or hits[0]['lean_locations'] or hits[0]['external_inputs']
                or not hits[0]['pdf_url'].endswith(f'/ANNS_v1_2.pdf#page={page + 18}')):
            raise ValueError(f'Invalid lecture lookup for {item}')
        check = subprocess.run([sys.executable, 'scripts/lookup.py', item, '--lean'],
                               cwd=ROOT, encoding='utf-8', capture_output=True)
        if (check.returncode != 2 or check.stdout.strip()
                or f'{item} has no Lean declarations' not in check.stderr):
            raise ValueError(f'Unexpected Lean lookup for a lecture reference: {item}')
    for term, item in [('多重調和延長', 'III.2.92'), ('Pluriharmonic extension', 'III.2.92'),
                       ('良い Stein 被覆', 'III.2.180'), ('Good Stein cover', 'III.2.180')]:
        hits = json.loads(subprocess.check_output(
            [sys.executable, 'scripts/lookup.py', term, '--json', '--status', 'notes'],
            cwd=ROOT, encoding='utf-8'))
        if not hits or hits[0]['id'] != item:
            raise ValueError(f'Unexpected lecture reference for {term}')
    dynamics = {
        **{f'III.3.{n}': 'proved' for n in (1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30)},
        **{f'III.3.{n}': 'definition' for n in (7, 17, 29)},
        'III.3.6': 'partial',
    }
    pending = {'III.3.25'}
    if ({row['id'] for row in refs if row['id'].startswith('III.3.')} != pending
            or any(rows[k]['status'] != 'not-started' or rows[k]['lean_declarations']
                   or rows[k]['external_inputs'] for k in pending)):
        raise ValueError('Chapter III §3 lecture-only references are out of sync')
    exterior = 'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.'
    if entries['III.3.23'][:2] != [exterior + 'lemma_3_23_i', exterior + 'lemma_3_23_ii']:
        raise ValueError('Expected both parts of III.3.23 in lecture order')
    for item in ('III.3.18', 'III.3.23', 'III.3.24', 'III.3.27', 'III.3.30'):
        if not entries.get(item) or rows[item]['remaining'] or rows[item]['external_inputs']:
            raise ValueError(f'Incomplete coverage for {item}')
    if entries['III.3.18'][0].endswith('.theorem_3_18_of_quadratic'):
        raise ValueError('III.3.18 must open the existence theorem without a boundary contact input')
    conditional_orbits = 'ANNS.ChapterIII.Dynamics.Perez.dense_orbits_of_266'
    if (entries['III.3.30'][0] == conditional_orbits
            or conditional_orbits not in rows['III.3.30']['lean_declarations']):
        raise ValueError('Check the complete and conditional forms of III.3.30')
    ueda_results = {
        'IV.1.13': 'proved',
        'IV.1.14': 'proved',
        'IV.1.22': 'proved',
        'IV.2.5': 'definition',
        'IV.2.6': 'partial',
        'IV.2.27': 'proved',
        'IV.2.28': 'proved',
        'IV.2.29': 'definition',
        'IV.2.30': 'proved',
        'IV.6.9': 'proved',
        'IV.8.1': 'partial',
        'IV.8.8': 'proved',
        'IV.2.26': 'proved',
        'IV.2.25': 'proved',
        'IV.2.19': 'proved',
        'IV.2.17': 'proved',
        'IV.2.16': 'proved',
        'IV.2.15': 'proved',
        'IV.2.14': 'proved',
        'IV.2.13': 'proved',
        'IV.2.10': 'proved',
        'IV.2.3': 'proved',
        'IV.1.11': 'definition',
        'IV.1.10': 'proved',
        'IV.1.9': 'definition',
        'IV.1.7': 'proved',
        'IV.1.6': 'proved',
        'IV.1.5': 'definition',
        'IV.1.4': 'proved',
        'IV.1.3': 'definition',
        'IV.1.2': 'definition',
        'IV.1.1': 'definition',
        'IV.2.1': 'definition',
        'IV.2.4': 'proved',
        'IV.2.7': 'definition',
        'IV.2.8': 'definition',
        'IV.2.9': 'proved',
        'IV.2.11': 'definition',
        'IV.2.18': 'proved',
        'IV.2.20': 'proved',
        'IV.2.21': 'definition',
        'IV.2.22': 'partial',
        'IV.2.23': 'proved',
        'IV.2.24': 'proved',
        'IV.6.5': 'definition',
        'IV.3.2': 'partial',
        'IV.3.3': 'partial',
        'IV.3.7': 'partial',
        'IV.6.1': 'definition',
        'IV.6.2': 'partial',
        'IV.6.3': 'partial',
        'IV.6.4': 'partial',
        'IV.6.15': 'proved',
        **{f'IV.3.{n}': 'partial' for n in (4, 5, 6, 8, 9)},
        'IV.6.14': 'partial',
        'IV.6.6': 'partial',
        'IV.6.7': 'partial',
        'IV.6.8': 'partial',
        'IV.7.1': 'proved',
        'IV.7.2': 'proved',
        'IV.7.3': 'proved',
        'IV.7.4': 'proved',
        'IV.8.3': 'partial',
        'IV.8.4': 'definition',
        'IV.8.5': 'partial',
        'IV.8.7': 'partial',
        'IV.8.11': 'proved',
        'IV.8.13': 'partial',
        'V.2.1': 'proved',
        'V.3.4': 'partial',
        'V.3.6': 'proved',
        'V.4.4': 'proved',
        'V.4.5': 'proved',
        'V.4.6': 'proved',
        'V.4.7': 'proved',
        'V.4.8': 'proved',
        'V.4.10': 'proved',
    }
    for item, status in {**ueda_results, **dynamics}.items():
        row = rows[item]
        if (row['status'] != status or row['external_inputs'] or any(x['id'] == item for x in refs)
                or (status == 'partial' and not row['remaining'])):
            raise ValueError(f'Unexpected coverage for {item}')
    for item in (*siegel, *ueda_results, *dynamics, 'I.8.53', 'II.3.65', 'II.3.73', 'II.Ex.2', 'III.Ex.1', 'III.Ex.2', 'III.Ex.3', 'III.1.5', 'III.1.18', 'III.1.25', 'III.1.28', 'III.1.37', 'III.1.41', 'III.1.44',
                 'III.2.1', 'III.2.8', 'III.2.12', 'III.2.15', 'III.2.19', 'III.2.22', 'III.2.25', 'III.2.26',
                 'III.2.27', 'III.2.37', 'III.2.43', 'III.2.52', 'III.2.53', 'III.2.55', 'III.2.56', 'III.2.57',
                 'III.2.64', 'III.2.65', 'III.2.66', 'III.2.67', 'III.2.68', 'III.2.69', 'III.2.70', 'III.2.71', 'III.2.72',
                 *(f'III.2.{n}' for n in range(73, 210) if f'III.2.{n}' not in questions)):
        if lookup(item, '--limit', '3') != entries[item][:3]:
            raise ValueError(f'Wrong order for selected citations of {item}')
        items = lookup(item, '--all')
        if len(items) != len(set(items)) or set(items) != set(rows[item]['lean_declarations']):
            raise ValueError(f'Incomplete --all result for {item}')
    for alias in ('III.2.(187)', 'Formula 187', '式 (187)'):
        if lookup(alias, '--limit', '1') != ['ANNS.ChapterIII.MetricRegularization.estimate_187']:
            raise ValueError('Unexpected entry point for equation (187)')
    for n, (parent, short) in {'164': ['III.2.57', 'GradientGraph.formula_164'], '172': ['III.2.96', 'RegularIntegration.Param.computes'], '202': ['III.2.146', 'IntersectionCup.formula_202_integral'], '203': ['III.2.146', 'IntersectionCup.formula_203_integral'], '204': ['III.2.146', 'ComplexGeometry.CurveMass.formula_204_geometric'], '173': ['III.2.99', 'ComplexGeometry.AnalyticGeometry.Integration.Lelong.formula_173'], '175': ['III.2.103', 'ComplexGeometry.AnalyticGeometry.Siu.formula_175'], '168': ['III.2.71', 'ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.formula_168']}.items():
        if lookup(f'式 ({n})', '--limit', '1') != ['ANNS.ChapterIII.' + short]:
            raise ValueError(f'Unexpected entry point for equation ({n})')
    if lookup('II.3.73', '--match', 'FORMULA73_REPRESENTATIVE', '--limit', '1') != [
            'ANNS.ChapterII.LocalDeRham.Supported.formula73_representative']:
        raise ValueError('Filtering declarations by suffix failed')
    for topic, first in [('Siegel', 'II.1.1'), ('優収束', 'II.1.1'),
                         ('Surface principalization', 'III.2.71'), ('曲面の主化', 'III.2.71'),
                         ('Normalization tower', 'III.2.72'), ('被約曲線の解消', 'III.2.72'),
                         ('Restriction of currents', 'III.2.100'), ('誘導体積', 'III.2.100'),
                         ('Good Stein basis', 'III.2.180'), ('良い Stein 開基', 'III.2.180'),
                         ('積分カレント', 'III.2.96'), ('Divisor current', 'III.2.98'),
                         ('Lelong–Poincaré', 'III.2.99'), ('Poincare-Lelong', 'III.2.99'),
                         ('Siu 分解', 'III.2.103'), ('First Chern class of a divisor', 'III.2.139'),
                         ('Mittag-Leffler', 'III.2.179'), ('Good Stein cover', 'III.2.180'),
                         ('Koebe', 'III.2.176'), ('一意化', 'III.2.176'),
                         ('Lojasiewicz', 'III.2.57'), ('Fornaess-Narasimhan', 'III.2.88'), ('Grauert', 'III.2.169'), ('岡カルタン', 'III.2.162'), ('Ueda', 'III.2.204'), ('岡の第二連接定理', 'III.2.163')]:
        hits = json.loads(subprocess.check_output([sys.executable, 'scripts/lookup.py', topic, '--json'],
                                                 cwd=ROOT, encoding='utf-8'))
        if not hits or hits[0]['id'] != first:
            raise ValueError(f'Wrong first match for {topic}')
    for term, suffix in [('式 (309)', '.suspension_309'), ('上田類', '.type_iff_conormal'),
                         ('Ueda example', '.remark_4_7_4_fixed'), ('class gamma', '.gamma_iff_rotation')]:
        hits = lookup(term, '--limit', '1')
        if len(hits) != 1 or not hits[0].endswith(suffix):
            raise ValueError(f'Unexpected suspension lookup for {term}')
    for term, suffix in [('開配置空間', '.theorem_2_55_open_configuration'),
                         ('stabilizing blowups', '.resolved_iff_settles'),
                         ('式 (288)', '.formula_288_range'), ('formula 289', '.theorem_3_6'),
                         ('有界な原始元', '.lemma_3_5'), ('comparable weights', '.theorem_3_6_weighted'),
                         ('FPLB', '.corollary_6_14'), ('任意種数の形式原理', '.surface_formal_principle')]:
        hits = lookup(term, '--limit', '1')
        if len(hits) != 1 or not hits[0].endswith(suffix):
            raise ValueError(f'Unexpected lookup for {term}')
    for term, suffix in [('特異集合がコンパクト', '.compact_singular_resolution'),
                         ('DesingularizationInput', '.Sheets.not_desingularizationInput'),
                         ('解消塔の反例', '.Sheets.counterexample'),
                         ('同じ零点集合', '.FormalSpace.Support.proposition_2_23'),
                         ('形式的一意性', '.Bundle.isomorphic_iff'),
                         ('式 (308)', '.RossiTest.formula_308'),
                         ('Peternell', '.Bundle.theorem_6_15')]:
        hits = lookup(term, '--limit', '1')
        if len(hits) != 1 or not hits[0].endswith(suffix):
            raise ValueError(f'Unexpected lookup for {term}')
    for term, suffix in [('コンパクト集合の近傍での有限解消', '.CompactPart.finite_near'),
                         ('gluing log resolutions', '.Compatible.log_singular'),
                         ('両立する局所解消', '.Compatible.smoothing'),
                         ('局所有限分解', '.LocalBlowups.factored_any_iff'),
                         ('茎と完備化', '.Cylinder.Plane.remark_2_20'),
                         ('発散する形式単元', '.AnalyticLine.example_2_22'),
                         ('intrinsic ideal', '.AnalyticLine.example_2_24'),
                         ('階乗級数の収束半径', '.PowerGerm.summable_factorial_iff'),
                         ('上田の可逆層', '.ComparisonLine.definition_6_5'),
                         ('式 (301)', '.ExtensionLine.formula_301')]:
        hits = lookup(term, '--limit', '1')
        if len(hits) != 1 or not hits[0].endswith(suffix):
            raise ValueError(f'Unexpected lookup for {term}')
    for term, suffix in [('特異集合の連結成分', '.resolve_compact_components'),
                         ('locally finite but no tower', '.LocalBlowups.strict_difference'),
                         ('two towers', '.LocalBlowups.two_not_one'),
                         ('最初の極限の必要性', '.LocalBlowups.essential_limit'),
                         ('有限ジェット', '.JetStage.jet_complex'),
                         ('successive jets', '.JetStage.closed_inclusion'),
                         ('平面の完備化', '.Cylinder.Plane.strict_comparison'),
                         ('形式ジェット', '.ANM.formalJet'),
                         ('茎と逆極限', '.JetStage.preserves_iff'),
                         ('茎が逆極限を保たない例', '.Plane.not_preserves_jet_limit')]:
        hits = lookup(term, '--limit', '1')
        if len(hits) != 1 or not hits[0].endswith(suffix):
            raise ValueError(f'Unexpected lookup for {term}')
    # Check the import and the first declaration for release examples.
    # Keyword searches can lead directly to a companion theorem.
    for terms, item, module, declaration in (
        (('III.3.5', '実二次無理数', 'Herman theorem'), 'III.3.5',
         'ANNSUedaBridge.HermanCircleCases',
         'ANNS.ChapterIII.Dynamics.theorem_3_5'),
        (('III.3.6', 'Diophantine circle conjugacy'), 'III.3.6',
         'ANNSUedaBridge.HermanCircleCases',
         'ANNS.ChapterIII.Dynamics.remark_3_6_analytic'),
        (('共通外側円環', 'common outer annulus'), 'III.3.23',
         'ANNS.ChapterIII.PerezCommonComposition',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.common_outer_composition'),
        (('III.3.18', 'Pérez-Marco', 'ペレス・マルコ'), 'III.3.18', 'ANNSUedaBridge.PerezInvariantCompactum', 'ANNS.ChapterIII.Dynamics.Perez.theorem_3_18'),
        (('III.3.24', 'Siegel disk', 'Siegel 円板の境界接触'), 'III.3.24', 'ANNSUedaBridge.PerezBoundaryContact', 'ANNS.ChapterIII.Dynamics.Perez.proposition_3_24'),
        (('III.3.27', '周期点', 'periodic points'), 'III.3.27', 'ANNSUedaBridge.PerezOnlyPeriodic', 'ANNS.ChapterIII.Dynamics.Perez.proposition_3_27'),
        (('III.3.30', '稠密軌道', 'dense orbits'), 'III.3.30', 'ANNSUedaBridge.PerezDenseBoundary', 'ANNS.ChapterIII.Dynamics.Perez.theorem_3_30'),
        (('(266)', '式 (266)', 'equation (266)'), 'III.3.30', 'ANNSUedaBridge.PerezComparison266', 'ANNS.ChapterIII.Dynamics.Perez.comparison_266'),
        (('IV.2.7', '形式複素空間', 'Bingener'), 'IV.2.7', 'ANNSUedaBridge.FormalSpaceDefinition', 'ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.IsFormal'),
        (('IV.2.8', '内在的厚化', 'intrinsic thickening'), 'IV.2.8', 'ANNSUedaBridge.FormalSpaceDefinition', 'ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.stage'),
        (('IV.2.9', '複素空間は形式複素空間', 'every complex space is formal'), 'IV.2.9', 'ANNSUedaBridge.FormalSpaceDefinition', 'ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.example_2_9'),
        (('IV.2.11', '形式複素空間の射', 'FCS'), 'IV.2.11', 'ANNSUedaBridge.FormalSpaceCategory', 'ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.definition_2_11'),
        (('IV.2.18', '連接イデアルに沿う完備化', 'formal completion'), 'IV.2.18', 'ANNSUedaBridge.FormalAdicProposition', 'ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.proposition_2_18'),
        (('V.4.7', '多重調和', 'pluriharmonic'), 'V.4.7', 'ANNS.ChapterIII.FlatLinePrimitive', 'ANNS.ChapterIII.FlatPrimitive.lemma_4_7'),
        (('V.4.8', '近似原始コチェイン', '(366)'), 'V.4.8', 'ANNS.ChapterIII.JetPrimitive', 'ANNS.ChapterIII.NormalJet.Patches.lemma_4_8'),
        (('IV.8.11', '共役ジェット', 'conjugacy jet'), 'IV.8.11', 'ANNSUedaBridge.SchroederLiftingCriterion', 'ANNS.ChapterIV.Conjugacy.proposition_8_11_germ'),
        (('V.4.10', 'アフィン直線束', 'Koike Ueda'), 'V.4.10', 'ANNSUedaBridge.AffineTheorem', 'ANNS.ChapterV.Affine.theorem_4_10'),
        (('IV.2.15', '形式複素空間の連接性', '形式複素空間のネーター性'), 'IV.2.15', 'ANNSUedaBridge.FormalIVCoherentStalks', 'ANNS.ChapterIV.SteinLimit.proposition_2_15'),
        (('IV.2.16', '連接加群の復元', '連接加群の逆極限'), 'IV.2.16', 'ANNSUedaBridge.FormalIVTheorem', 'ANNS.ChapterIV.SteinLimit.FormalModules.theorem_2_16'),
        (('IV.2.17', '閉形式部分空間', 'closed formal subspace'), 'IV.2.17', 'ANNSUedaBridge.FormalConsequencesClosed', 'ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.proposition_2_17'),
        (('IV.2.19', '完備化の完全性', '連接加群の完備化'), 'IV.2.19', 'ANNSUedaBridge.FormalConsequencesCompletion', 'ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.proposition_2_19'),
        (('IV.2.25', '形式ジェット関手', 'formal jet functor'), 'IV.2.25', 'ANNSUedaBridge.FormalJetFunctorDefinition', 'ANNS.ChapterIV.ANM.proposition_2_25'),
        (('IV.2.26', 'ジェットのモデル独立性', 'model independence of jets'), 'IV.2.26', 'ANNSUedaBridge.FormalJetFunctorProposition', 'ANNS.ChapterIV.ANM.proposition_2_26'),
        (('III.3.23(ii)', '回転数の連続性', 'common annulus'), 'III.3.23',
         'ANNSUedaBridge.PerezCommonContinuity',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.lemma_3_23_ii'),
        (('指数和', 'index sum'), 'III.2.178',
         'ANNS.ChapterIII.CanonicalIndexFormula',
         'ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.canonical_index_formula'),
        (('III.3.11',), 'III.3.11',
         'ANNSUedaBridge.HermanOptimal',
         'ANNS.ChapterIII.Dynamics.remark_3_11_optimal'),
        (('Herman 数', 'Herman condition', '大域 Herman 条件'), 'III.3.11',
         'ANNSUedaBridge.HermanOptimalRational',
         'ANNS.ChapterIII.Dynamics.remark_3_11_global_class'),
        (('局所 Brjuno 条件',), 'III.3.11',
         'ANNSUedaBridge.HermanOptimalLocal',
         'ANNS.ChapterIII.Dynamics.remark_3_11_local_iff'),
        (('III.2.178',), 'III.2.178',
         'ANNS.ChapterIII.CurveUniformizationCriterion',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.classification'),
        (('KAM 法', 'Newton corrections'), 'III.3.13',
         'ANNSUedaBridge.NewtonSiegel',
         'ANNS.ChapterIII.Dynamics.remark_3_13_i'),
        (('円板被覆', 'degree of the canonical bundle'), 'III.2.177',
         'ANNS.ChapterIII.PoincareCurveDegree',
         'ANNS.ChapterIII.ComplexGeometry.PoincareDescent.disk_reference'),
        (('正準束の正値性', 'Poincaré metric'), 'III.2.177',
         'ANNS.ChapterIII.PoincareOriginalCanonical',
         'ANNS.ChapterIII.ComplexGeometry.PoincareDescent.positive_original'),
        (('楕円曲線の平面三次曲線', 'Weierstrass cubic'), 'III.2.177',
         'ANNS.ChapterIII.WeierstrassFubiniStudy',
         'ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.elliptic_case'),
        (('式 (264)', 'III.3.22'), 'III.3.22',
         'ANNS.ChapterIII.PerezAreaTheorem',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.lemma_3_22'),
        (('面積定理',), 'III.3.22',
         'ANNS.ChapterIII.PerezAreaTheorem',
         'ANNS.ChapterIII.Dynamics.Perez.Area.finite_area'),
        (('Laurent remainder',), 'III.3.22',
         'ANNS.ChapterIII.PerezAreaTheorem',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.laurent_remainder'),
        (('外部写像の Laurent 展開',), 'III.3.22',
         'ANNS.ChapterIII.PerezOddLaurent',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.laurent_series'),
        (('円周上の Bessel 不等式',), 'III.3.22',
         'ANNS.ChapterIII.PerezBessel',
         'ANNS.ChapterIII.Dynamics.Perez.Bessel.circle_lower'),
        (('円環上の面積下界',), 'III.3.22',
         'ANNS.ChapterIII.PerezPolar',
         'ANNS.ChapterIII.Dynamics.Perez.polar_lower_bound'),
        (('円筒上の正則座標',), 'III.3.12',
         'ANNSUedaBridge.CylinderStraightening',
         'ANNS.ChapterIII.Dynamics.Renormalization.straighten_cylinder'),
        (('円筒上の ∂̄ 方程式',), 'III.3.12',
         'ANNSUedaBridge.CylinderInverse',
         'ANNS.ChapterIII.Dynamics.Renormalization.source_inverse'),
        (('円筒の Fourier 復元',), 'III.3.12',
         'ANNSUedaBridge.CylinderFourier',
         'ANNS.ChapterIII.Dynamics.Renormalization.Window.reconstruction'),
        (('円筒の周期化',), 'III.3.12',
         'ANNSUedaBridge.CylinderKernel',
         'ANNS.ChapterIII.Dynamics.Renormalization.Profile.patch'),
        (('外部写像の上界', 'exterior growth'), 'III.3.22',
         'ANNS.ChapterIII.PerezLaurentUpper',
         'ANNS.ChapterIII.Dynamics.Perez.Exterior.leading_le'),
        (('非同型の段',), 'III.2.72',
         'ANNS.ChapterIII.SyncExactChanges',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.OrderedBlowups.exact_changes'),
        (('特異集合の一致',), 'III.2.72',
         'ANNS.ChapterIII.SyncChangedSingular',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.ResolvedFamily.change_loci'),
        (('等角貼り合わせ', 'conformal welding'), 'III.3.11',
         'ANNSUedaBridge.WeldingOutsideChart',
         'ANNS.ChapterIII.Dynamics.Welding.JordanDisk.exterior_chart'),
        (('Brjuno', 'III.3.12', 'ブリュノ条件'), 'III.3.12',
         'ANNSUedaBridge.BrjunoYoccoz',
         'ANNS.ChapterIII.Dynamics.remark_3_12_unconditional'),
        (('二次式の線形化判定',), 'III.3.12',
         'ANNSUedaBridge.BrjunoYoccoz',
         'ANNS.ChapterIII.Dynamics.Quadratic.brjuno_yoccoz'),
        (('Brjuno 条件の必要性',), 'III.3.12',
         'ANNSUedaBridge.BrjunoYoccoz',
         'ANNS.ChapterIII.Dynamics.Quadratic.Linearizable.brjuno'),
        (('すべての正則な芽の線形化',), 'III.3.12',
         'ANNSUedaBridge.BrjunoYoccoz',
         'ANNS.ChapterIII.Dynamics.brjuno_iff_all'),
        (('Marmi criterion',), 'III.3.12',
         'ANNSUedaBridge.BrjunoYoccoz',
         'ANNS.ChapterIII.Dynamics.Quadratic.marmi_criterion'),
        (('外部写像の収束', 'III.3.23'), 'III.3.23',
         'ANNS.ChapterIII.PerezNormalizedExterior',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.lemma_3_23_i'),
        (('逆写像の局所一様収束',), 'III.3.23',
         'ANNS.ChapterIII.PerezInverseUniform',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.exterior_inverse_locally_uniform'),
        (('外部写像の正規族',), 'III.3.23',
         'ANNS.ChapterIII.PerezOddMontel',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.exterior_montel'),
        (('逆写像の共通定義域',), 'III.3.23',
         'ANNS.ChapterIII.PerezOddAvoid',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.exterior_local_coverage'),
        (('Brjuno sufficiency',), 'III.3.12',
         'ANNSUedaBridge.BrjunoSufficiency',
         'ANNS.ChapterIII.Dynamics.remark_3_12_sufficient'),
        (('二次族の線形化',), 'III.3.12',
         'ANNSUedaBridge.QuadraticBrjuno',
         'ANNS.ChapterIII.Dynamics.Quadratic.of_brjuno'),
        (('混合多項式',), 'III.2.55',
         'ANNS.ChapterIII.WeierstrassMixedSystem',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.MixedPolynomialSystem.theorem_2_55'),
        (('多項式符号',), 'III.2.55',
         'ANNS.ChapterIII.WeierstrassPolynomialSigns',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55_polynomial_signs'),
        (('回転数比較',), 'III.3.30',
         'ANNS.ChapterIII.PerezRotationLimits',
         'ANNS.ChapterIII.Dynamics.Perez.rotation_of_two_limits'),
        (('素因子の解消',), 'III.2.72',
         'ANNS.ChapterIII.SyncComponentSources',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.prime_resolver'),
        (('解析的部分集合の解消',), 'III.2.72',
         'ANNS.ChapterIII.SyncSubsetSource',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.resolved_source'),
        (('広中', '特異点解消', '局所有限な非特異化', 'locally finite smoothing', 'resolution of singularities', '順序付き解消', 'III.2.72'), 'III.2.72',
         'ANNS.ChapterIII.SyncOrderedResolutionTheorem',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.theorem_2_72_ordered'),
        (('locally finite but no tower',), 'III.2.72',
         'ANNS.ChapterIII.LocalBlowDifference',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_difference'),
        (('外部調和測度', '調和測度の全台性', 'harmonic measure', 'III.3.29'), 'III.3.29',
         'ANNS.ChapterIII.PerezRotationLimits',
         'ANNS.ChapterIII.Dynamics.Perez.harmonic_measure_full'),
        (('滑らかな向き付き分割', 'smooth oriented triangulation'), 'III.2.146',
         'ANNS.ChapterIII.CupTriangulable',
         'ANNS.ChapterIII.IntersectionCup.triangulable_of_pure'),
        (('シュワルツ微分', 'Herman linearization', 'III.3.13'), 'III.3.13',
         'ANNSUedaBridge.HermanIdentification',
         'ANNS.ChapterIII.Dynamics.herman'),
        (('III.2.55',), 'III.2.55',
         'ANNS.ChapterIII.WeierstrassComplexGlobal',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55_global'),
        (('適合三角形分割',), 'III.2.55',
         'ANNS.ChapterIII.WeierstrassComplexGlobal',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55_global'),
        (('半解析的集合の三角形分割',), 'III.2.55',
         'ANNS.ChapterIII.WeierstrassGlobal',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.semianalytic_global'),
        (('実解析的三角形分割',), 'III.2.55',
         'ANNS.ChapterIII.WeierstrassGlobal',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.real_triangulation'),
        (('強変形収縮近傍', 'III.2.56'), 'III.2.56',
         'ANNS.ChapterIII.AnalyticNeighborhoodGlobal',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_pair_global'),
        (('整数係数特異ホモロジー',), 'III.2.56',
         'ANNS.ChapterIII.AnalyticNeighborhoodGlobal',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.compact_homology_global'),
        (('滑らかな円周共役の反例',), 'III.3.11',
         'ANNSUedaBridge.WeldingLiftConclusion',
         'ANNS.ChapterIII.Dynamics.remark_3_11_smooth_rotation'),
        (('円周微分同相の摂動',), 'III.3.11',
         'ANNSUedaBridge.SmoothCounterexample',
         'ANNS.ChapterIII.Dynamics.Stability.perturbation'),
        (('外部一様化の境界正則性',), 'III.3.11',
         'ANNSUedaBridge.WeldingSmoothBoundary',
         'ANNS.ChapterIII.Dynamics.Welding.exterior_uniformization'),
        (('二次式からの線形化',), 'III.3.12',
         'ANNSUedaBridge.QuadraticTransfer',
         'ANNS.ChapterIII.Dynamics.remark_3_12_transfer'),
        (('Brjuno 項の有界性',), 'III.3.12',
         'ANNSUedaBridge.QuadraticTerms',
         'ANNS.ChapterIII.Dynamics.Quadratic.Linearizable.term_bound'),
        (('小分母の指数下界',), 'III.3.12',
         'ANNSUedaBridge.QuadraticTerms',
         'ANNS.ChapterIII.Dynamics.Quadratic.Linearizable.exponential'),
        (('Brjuno 級数の各項が非有界',), 'III.3.12',
         'ANNSUedaBridge.QuadraticTerms',
         'ANNS.ChapterIII.Dynamics.Quadratic.unbounded_terms'),
        (('III.3.13(ii)',), 'III.3.13',
         'ANNSUedaBridge.QuadraticTransfer',
         'ANNS.ChapterIII.Dynamics.remark_3_13_ii'),
        (('(259)',), 'III.3.16',
         'ANNSUedaBridge.ParabolicOrder',
         'ANNS.ChapterIII.Dynamics.equation_259'),
        (('(260)',), 'III.3.16',
         'ANNSUedaBridge.FatouExactModel',
         'ANNS.ChapterIII.Dynamics.Fatou.Reciprocal.abel'),
        (('(261)', 'Leau–Fatou flower'), 'III.3.16',
         'ANNSUedaBridge.AbelRepelling',
         'ANNS.ChapterIII.Dynamics.equation_261'),
        (('花弁と収束',), 'III.3.16',
         'ANNSUedaBridge.AbelBasin',
         'ANNS.ChapterIII.Dynamics.Fatou.Flower.converges_iff'),
        (('円環上の反射等式',), 'III.3.20',
         'ANNS.ChapterIII.CircleMirrorIdentity',
         'ANNS.ChapterIII.Dynamics.Reflection.symmetry'),
        (('外部写像の無限遠',), 'III.3.22',
         'ANNS.ChapterIII.PerezRegularPart',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.regularPart_unit'),
        (('外部写像の除外値',), 'III.3.22',
         'ANNS.ChapterIII.PerezOmitted',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.diskMap_omits'),
        (('正規化した円板写像の第2係数',), 'III.3.22',
         'ANNS.ChapterIII.PerezOmitted',
         'ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.second_coefficient'),
        (('解消の重複度',), 'III.2.72',
         'ANNS.ChapterIII.SyncSingularMultiplicity',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.ResolvedFamily.analytic_multiplicity'),
        (('重複度の上半連続性',), 'III.2.72',
         'ANNS.ChapterIII.SyncSingularMultiplicity',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.ResolvedFamily.upper_multiplicity'),
        (('例外集合の局所方程式',), 'III.2.72',
         'ANNS.ChapterIII.SyncReducedExceptional',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.ResolvedFamily.crossing_equations'),
        (('最小の例外集合',), 'III.2.72',
         'ANNS.ChapterIII.SyncMinimalChange',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.OrderedBlowups.least_exceptional'),
        (('III.2.71',), 'III.2.71',
         'ANNS.ChapterIII.SyncGlobalLog',
         'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.theorem_2_71_global'),
        (('III.2.146',), 'III.2.146',
         'ANNS.ChapterIII.CompactDivisorComparison',
         'ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.lemma_2_146'),
        (('III.3.20',), 'III.3.20',
         'ANNS.ChapterIII.PerezRotationDynamics',
         'ANNS.ChapterIII.Dynamics.Perez.lemma_3_20'),
        (('III.3.21',), 'III.3.21',
         'ANNS.ChapterIII.PerezExteriorEstimates',
         'ANNS.ChapterIII.Dynamics.Perez.lemma_3_21'),
        (('III.3.28',), 'III.3.28',
         'ANNS.ChapterIII.PerezAngleLimits',
         'ANNS.ChapterIII.Dynamics.Perez.lemma_3_28_angles'),
        (('III.2.(202)',), 'III.2.(202)',
         'ANNS.ChapterIII.CupUnconditional',
         'ANNS.ChapterIII.IntersectionCup.formula_202_integral'),
        (('III.2.(203)',), 'III.2.(203)',
         'ANNS.ChapterIII.CupUnconditional',
         'ANNS.ChapterIII.IntersectionCup.formula_203_integral'),
    ):
        for term in terms:
            script = subprocess.check_output(
                [sys.executable, 'scripts/lookup.py', term, '--lean', '--limit', '1'],
                cwd=ROOT, encoding='utf-8')
            if (re.findall(r'^import (\S+)', script, re.M) != [module]
                    or re.findall(r'^#check (\S+)', script, re.M) != [declaration]
                    or re.findall(r'^-- ANNS (\S+) ', script, re.M) != [item]
                    or 'remains open.' in script or '原文の一般形は未解決です' in script):
                raise ValueError(f'Unexpected public Lean example for {term}')
    # Chapter III depends on a fixed subset of the independently importable Oka library.
    provenance = json.loads((ROOT/'docs/CHAPTER_III_SOURCES.json').read_text(encoding='utf-8'))
    # Index only files shipped with this release. The combined digest below
    # pins their normalized contents, including the Chapter III extensions.
    paths = provenance['extension_sources']
    if (len(paths) != 1393 or paths != sorted(set(paths))
            or any(not re.fullmatch(r'ANNS/ChapterIII/[A-Za-z0-9_]+[.]lean', p) for p in paths)):
        raise ValueError('Unexpected Chapter III file list')
    def normalized_sha(path):
        return hashlib.sha256((ROOT/path).read_bytes().replace(b'\r\n', b'\n')).hexdigest()

    if normalized_sha('ANNS/ChapterIII.lean') != '298cfa680016350d1a13759e649f5fb7957614ac07767ecae6018685810c6734':
        raise ValueError('Unexpected Chapter III root module')
    extensions = {path: normalized_sha(path) for path in paths}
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
    if sorted(start) != provenance['direct_imports'] or sorted(closure(start)) != provenance['oka_sources']:
        raise ValueError('Chapter III imports or transitive Oka dependencies have changed')
    public = imports(ROOT/'Oka.lean', public_only=True)
    if (sorted(public) != oka['direct_imports'] or len(public) != oka['direct_import_count']
            or closure(public, public_only=True) != implementations):
        raise ValueError('The public import closure of Oka.lean does not cover the Oka snapshot')
    chapter = {item for item in entries if item.startswith('III.')}
    if set(provenance['entries']) != chapter or chapter != (
            {'III.Ex.1', 'III.Ex.2', 'III.Ex.3'} | {f'III.1.{n}' for n in range(1, 46)}
            | ({f'III.2.{n}' for n in range(1, 210)} - set(questions))
            | set(dynamics)):
        raise ValueError('Chapter III coverage is out of sync')
    declared = [name for item in chapter for name in rows[item]['lean_declarations']]
    sample = (ROOT/'Verification/Catalog.lean').read_text(encoding='utf-8')
    supplements = json.loads((ROOT/'docs/chapter-iii-supplement.json').read_text(encoding='utf-8'))
    expected = {f'III.1.({n})' for n in range(120, 136)} | {f'III.1.P{p}' for p in (363, 365, 369, 371, 373)}
    expected.update(f'III.2.({n})' for n in [*range(138, 187), 196, 197, 198, 199, 200, 201, 202, 203, 204, 218, 219, 220, 229, 230, 246, 395])
    if set(supplements) != expected or set(provenance['supplemental_ids']) != expected:
        raise ValueError('Chapter III supplemental references are out of sync')
    extra = [name for item in supplements.values() for name in item['lean_declarations']]
    legacy = set(provenance['retained_from_053'])
    # Preserve the old (202)/(203) checks even though only the new
    # unconditional entry points are advertised in the two supplements.
    main_sample, compatibility = sample.split('/- Compatibility only.', 1)
    older = re.findall(r'^#check (\S+)', compatibility, re.M)
    if (len(older) != 382 or len(set(older)) != len(older)
            or not set(older).isdisjoint(extra + declared)
            or len(declared) != 32860 or len(set(declared)) != 32074
            or len(extra) != 1969 or len(legacy) != 2
            or not legacy.issubset(rows['III.1.18']['lean_declarations'])
            or len(set(extra + declared)) != 33627
            or sorted(set(extra + declared) - legacy) != sorted(re.findall(r'^#check (\S+)', main_sample, re.M))):
        raise ValueError('Chapter III declaration check is out of sync')
    partial_formulas = []
    conditional = {}
    for n in (202, 203):
        item = f'III.2.({n})'
        part = supplements[item]
        declarations = part['lean_declarations']
        prefix = 'ANNS.ChapterIII.IntersectionCup.'
        if (part['status'] != 'proved' or part['external_inputs'] or part['remaining']
                or declarations[0] != prefix + f'formula_{n}_integral'
                or prefix + f'formula_{n}_cells' not in declarations
                or prefix + 'triangulable_of_pure' not in declarations):
            raise ValueError(f'Check the two unconditional proofs of {item}')
    for key, part in supplements.items():
        if part['pdf_page'] != part['printed_page'] + 18 or lookup(key, '--all') != part['lean_declarations']:
            raise ValueError(f'Invalid supplemental lookup for {key}')
        expected_status = 'partial' if key in partial_formulas else 'conditional' if key in conditional else 'proved'
        if part['status'] != expected_status or part['external_inputs'] != conditional.get(key, []):
            raise ValueError(f'Unexpected status or assumption for {key}')
        if key in partial_formulas and (not part.get('remaining') or not lookup(key, '--status', 'partial')):
            raise ValueError(f'Incomplete scope statement for {key}')
    for n in (55, 56, 71, 72, 96, 98, 99, 100, 103, 139):
        key = f'III.2.{n}'
        if rows[key]['status'] != 'proved' or rows[key]['external_inputs']:
            raise ValueError(f'Unexpected dependence on an external theorem in {key}')
        if lookup(key, '--limit', '1', '--status', 'proved') != entries[key][:1]:
            raise ValueError(f'Wrong entry point for {key}')
    if rows['III.2.164']['status'] != 'proved' or rows['III.2.56']['status'] != 'proved':
        raise ValueError('Unexpected status for a remark in Chapter III')
    partial = {k for k, status in dynamics.items() if status == 'partial'}
    if {k for k in chapter if rows[k]['status'] == 'partial'} != partial:
        raise ValueError('The partial entries do not match this release')
    for item in partial:
        if not rows[item]['remaining'] or not lookup(item, '--status', 'partial'):
            raise ValueError('No description of the remaining work for ' + item)
    if {k for k in chapter if rows[k]['status'] == 'conditional'} != set(conditional) - set(supplements):
        raise ValueError('The conditional entries do not match this release')
    if any(rows[k]['external_inputs'] for k in chapter):
        raise ValueError('No Chapter III catalog entry should require a tracked external theorem')
    print(f"OKA_OK: {len(public)} public imports, {len(implementations)} modules. "
          f"Chapter III uses {len(start)} direct imports, {len(provenance['oka_sources'])} modules, "
          f"{len(set(declared))} distinct declarations and {len(extra)} supplemental declarations.")
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide)\b')
    lean_files = [ROOT/'ANNS.lean', ROOT/'Oka.lean', *sorted((ROOT/'Oka').rglob('*.lean')), *sorted((ROOT/'ANNS').rglob('*.lean')),
                  *sorted((ROOT/'Examples').rglob('*.lean'))]
    ueda = json.loads((ROOT/'docs/ueda-sources.json').read_text(encoding='utf-8'))
    # The manifest records the shared files. Add the three source trees directly
    # before checking the complete set of paths and normalized contents below.
    if (len(ueda['release_hashes']) != 100 or any(
            k != 'ANNS.lean' and not k.startswith(('ANNS/', 'Examples/')) for k in ueda['release_hashes'])):
        raise ValueError('Unexpected list of shared Ueda files')
    for name in ('UedaTypeLinearization', 'ANNSUeda', 'ANNSUedaBridge'):
        for path in sorted((ROOT/name).rglob('*.lean')):
            lean_files.append(path)
            key = path.relative_to(ROOT).as_posix()
            data = path.read_bytes().replace(b'\r\n', b'\n')
            ueda['release_hashes'][key] = hashlib.sha256(data).hexdigest()
    if len(ueda['release_hashes']) != 3640:
        raise ValueError('Unexpected size of the Ueda release')
    # Pin the exact Chapter III and Ueda files used by this revision.
    pinned = {**extensions, **ueda['release_hashes']}
    digest = hashlib.sha256(json.dumps(pinned, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    if len(pinned) != 5033 or digest != '9b0a9a0839ddbe997369fbde48401dabbe5db26e4ba43b90f76cc0ec1dd43daf':
        raise ValueError('The Chapter III and Ueda source manifests do not match this revision')
    for source, h in ueda['release_hashes'].items():
        if hashlib.sha256((ROOT/source).read_bytes().replace(b'\r\n', b'\n')).hexdigest() != h:
            raise ValueError(f'Unexpected Ueda release source {source}')
    for path in lean_files:
        code = without_comments_and_strings(path.read_text(encoding='utf-8'))
        # "unsafe" is the final component of a theorem name in these two lines.
        # Mask just that component, keeping all other tokens and line numbers.
        if path == ROOT/'ANNS/ChapterIII/ProtectedFaces.lean':
            code = code.replace('theorem Refines.unsafe (h : Refines T U G)',
                                'theorem Refines.______ (h : Refines T U G)', 1)
        if path == ROOT/'ANNS/ChapterIII/MeshStages.lean':
            code = code.replace('obtain ⟨hc,hu⟩ := h.unsafe hg hf hn',
                                'obtain ⟨hc,hu⟩ := h.______ hg hf hn', 1)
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
    active = {x['id']: x['used_by'] for x in registry['inputs']}
    if active or registry['supplemental_inputs']:
        raise ValueError('Unexpected active external input')
    triangulation, = (x for x in registry['discharged_inputs'] if x['id'] == 'real-analytic-triangulation')
    base = 'ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.'
    if (triangulation['status'] != 'proved' or triangulation.get('used_by')
            or triangulation['formerly_used_by'] != ['III.2.55']
            or triangulation['discharged_in'] != 'v0.78.0'
            or triangulation['formal_declaration'] != base + 'RealTriangulation'
            or triangulation['proof_declaration'] != base + 'real_triangulation'
            or base + 'real_triangulation' not in entries['III.2.55']
            or entries['III.2.55'][0] != base + 'theorem_2_55_global'
            or entries['III.2.56'][:2] != [base + 'analytic_pair_global', base + 'compact_homology_global']):
        raise ValueError('Missing discharge of the real analytic triangulation input')
    cells, = (x for x in registry['discharged_inputs'] if x['id'] == 'smooth-oriented-triangulation')
    if (cells['status'] != 'proved' or cells.get('used_by')
            or cells['formerly_used_by'] != ['III.2.(202)', 'III.2.(203)']
            or cells['proof_declaration'] != 'ANNS.ChapterIII.IntersectionCup.triangulable_of_pure'):
        raise ValueError('Missing discharge of the oriented-cell input')
    record, = registry['refuted_inputs']
    retired = {k: row['retired'] for k, row in rows.items() if row.get('retired')}
    if (record['status'] != 'refuted' or record['used_by'] or record['retired_by_entry'] != retired
            or len(retired) != 8 or sum(map(len, retired.values())) != 22
            or len(record['proof_dependencies_checked']) != 20
            or record['formal_declaration'] not in retired['III.2.72']
            or record['refutation'] not in entries['III.2.72']
            or record['counterexample'] not in entries['III.2.72']
            or not any(n.endswith('.resolve_compact_components') for n in entries['III.2.72'])
            or not entries['III.2.72'][0].endswith('.Synchronization.theorem_2_72_ordered')):
        raise ValueError('Stale record for the refuted global sequence premise')
    for key, names in retired.items():
        if set(names) & set(entries[key]) or not set(names) <= set(rows[key]['lean_declarations']):
            raise ValueError('Invalid legacy declarations at ' + key)
        code = subprocess.check_output([sys.executable, 'scripts/lookup.py', key, '--lean', '--all'],
                                       cwd=ROOT, encoding='utf-8')
        if key == 'III.2.72' and ('indexed by rational numbers' not in code
                                or '局所有限な順序付き解消' not in code or '自然数順' not in code):
            raise ValueError('Missing distinction between the ordered resolution and the refuted premise')
        if code.count('[refuted premise]') != len(names) or code.count('反証済みの前提') != len(names):
            raise ValueError('Missing notice for a refuted premise at ' + key)
    # products() validates input provenance and the exact dependent catalog entries.
    # Explicit theorem parameters are not global axioms; keep the kernel audit unchanged.
    expected = {key: [k for k, part in supplements.items() if key in part['external_inputs']]
                for key in {id_ for part in supplements.values() for id_ in part['external_inputs']}}
    if {item['id']:item['used_by'] for item in registry['supplemental_inputs']} != expected:
        raise ValueError('Supplementary formula inputs differ from the registry')
    print('EXTERNAL_INPUTS: none')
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
              'Verification/SiegelCheck.lean', 'Verification/UedaCheck.lean', 'Verification/ChapterIICheck.lean', 'Verification/ChapterIIICheck.lean',
              'Verification/Integration.lean', 'Verification/Catalog.lean']
    checks += [p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'Verification').glob('*Audit.lean'))
               if p.name != 'AxiomAudit.lean']
    checks += [p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'Examples').glob('*.lean'))]
    checks += ['Verification/AuditCompactHomology.lean','Verification/AuditHomologyStatements.lean']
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
                ueda = re.search(r'^UEDA_AUDIT_OK: (\d+) Ueda declarations; no additional axioms', output, re.M)
                if not ueda or int(ueda.group(1)) < 1:
                    raise ValueError('Ueda axiom audit did not report success')
                print(ueda.group(0))
                for decl in ('ANNS.ChapterIV.SmoothCurve.theorem_8_13', 'ANNS.ChapterV.theorem_4_6',
                             'ANNS.ChapterV.theorem_4_6_normalized', 'ANNS.ChapterV.theorem_4_6_little_o'):
                    if f'AXIOMS {decl}: ' not in output:
                        raise ValueError(f'Missing audit record for {decl}')
                oka = re.search(r'OKA_AUDIT_OK: (\d+) Oka declarations; no additional axioms', output)
                if not oka or int(oka.group(1)) < 1:
                    raise ValueError('Oka axiom audit did not report success')
                print(oka.group(0))
                siegel = re.search(r'^SIEGEL_AUDIT_OK: (\d+) Siegel declarations; no additional axioms$', output, re.M)
                if not siegel or not 0 < int(siegel.group(1)) <= int(match.group(1)):
                    raise ValueError('Siegel axiom audit did not report success')
                for name in ('SiegelMajorant.theorem_II_1_1', 'SiegelMajorant.theorem_II_1_1_exists'):
                    if f'AXIOMS {name}: ' not in output:
                        raise ValueError(f'Missing audit record for {name}')
                print(siegel.group(0))
            elif name.endswith('ClosureAudit.lean'):
                # Following all constructors in an inductive family may add dependencies.
                # Compare both axiom sets and reject new, missing or repeated differences.
                orientation = 'SurfaceDegree.Orientation'
                monomial = 'ComplexGeometry.AnalyticGeometry.Resolution.Monomial.'
                known = {
                    'ComplexGeometry.CurveReference.branch._proof_1': '[]',
                    'ComplexGeometry.PointBlowup.Points.outside': '[]',
                    **{orientation + s: '[]' for s in ('', '.ctorIdx', '.dim')},
                    **{orientation + s: '[propext]' for s in ('.nonempty', '.sign', '.square', '.unit')},
                    **{monomial + s: '[]' for s in ('PairPlan', 'PairPlan.finish', 'Plan.finish',
                                                    'Schedule.finish', 'PairPlan.below.finish')},
                }
                allowed = '[propext, Classical.choice, Quot.sound]'
                expected = {f'DIFFERENCE ANNS.ChapterIII.{k} standard {v} graph {allowed}'
                            for k, v in known.items()}
                differences = re.findall(r'^DIFFERENCE .*?\bgraph \[.*?\]', output, re.M | re.S)
                if (not re.search(rf'^CLOSURE_OK .*differences={len(expected)}$', output, re.M)
                        or output.count('DIFFERENCE ') != len(expected)
                        or {' '.join(d.split()) for d in differences} != expected
                        or 'ALLOWED_ONLY ' + allowed not in ' '.join(output.split())):
                    raise ValueError('Chapter III axiom dependency comparison failed')
                print(f'CHECK_OK: {name}')
            elif name.endswith('NaturalInputAudit.lean'):
                record, = json.loads((ROOT/'docs/external-inputs.json').read_text(encoding='utf-8'))['refuted_inputs']
                uses = {n for names in record['retired_by_entry'].values() for n in names}
                uses.remove(record['formal_declaration'])
                uses.update(record['negative_and_obstruction_results'])
                reported = re.findall(r'\bINPUT_USE (\S+) explicit=true\b', output)
                passed = re.findall(r'\bINPUT_FREE (\S+)', output)
                scan = re.search(r'\bINPUT_SCAN_OK roots=\d+ reachable=\d+ edges=\d+ uses=24\b', output)
                if (not scan or len(passed) != 20 or set(passed) != set(record['proof_dependencies_checked'])
                        or len(reported) != 24 or set(reported) != uses or 'explicit=false' in output):
                    raise ValueError('Unexpected dependencies on the refuted DesingularizationInput')
                print(scan.group(0))
                print(f'CHECK_OK: {name}')
            elif Path(name).name in INPUT_AUDITS:
                marker, roots, exclusions = INPUT_AUDITS[Path(name).name]
                signatures = re.findall(rf'^({marker} roots={roots} reachable=[1-9]\d* excluded={exclusions})$',
                                        output, re.M)
                if len(signatures) != 1 or output.count(marker) != 1:
                    raise ValueError(f'No unique successful dependency audit for {name}')
                print(signatures[0])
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
