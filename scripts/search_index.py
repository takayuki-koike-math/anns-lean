"""Build a bilingual, offline ANNS finder from the checked catalog."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"


def read(name):
    return json.loads((DOCS / (name + ".json")).read_text(encoding="utf-8"))


def render():
    preferred = read("entrypoints")
    labels = {lang: {**read(f"chapter-i-{lang}"), **read(f"chapter-ii-{lang}"), **read(f"chapter-iii-{lang}")}
              for lang in ("en", "ja")}
    for entry in read("ueda-index"):
        for lang, table in labels.items():
            table[entry["id"]] = entry[lang]
    guides = {"III.2.72": "RESOLUTION", "IV.3.4": "JET_SERIES", "IV.6.14": "ELLIPTIC_LINE",
              **{f"IV.3.{n}": "FLAT_BOUNDS" for n in (5, 6, 8, 9)}}
    guides.update(dict.fromkeys(['IV.2.23', 'IV.3.2', 'IV.3.3', 'IV.3.7', 'IV.6.1', 'IV.6.2', 'IV.6.3', 'IV.6.4', 'IV.6.15'], "FORMAL_PRINCIPLE"))
    guides.update(dict.fromkeys(['IV.2.20', 'IV.2.22', 'IV.2.23', 'IV.2.24', 'IV.6.4'], 'ADIC_GERMS'))
    guides['IV.6.5'] = 'ADIC_GERMS'
    guides.update(dict.fromkeys(['IV.2.1', 'IV.2.4', 'IV.2.20', 'IV.2.21', 'IV.2.22'], 'JET_LIMIT'))
    dynamics_guides = {'III.3.23': 'exterior-convergence', 'III.3.18': 'local-dynamics', 'III.3.24': 'local-dynamics', 'III.3.30': 'siegel-compacta', 'III.3.27': 'siegel-compacta'}
    formal_guides = {'IV.2.7': 'formal-spaces', 'IV.2.8': 'formal-spaces', 'IV.2.9': 'formal-spaces', 'IV.2.11': 'formal-spaces', 'IV.2.18': 'completion', 'V.4.7': 'primitives', 'V.4.8': 'primitives'}
    jet_affine_guides = {'IV.8.11': 'obstruction', 'V.4.10': 'affine'}
    formal_guides.update({'IV.2.10': 'formal-spaces', 'IV.2.13': 'stein-compacta', 'IV.2.14': 'stein-compacta', 'IV.2.15': 'stein-compacta', 'IV.2.16': 'formal-modules', 'IV.2.17': 'closed-formal', 'IV.2.18': 'completion', 'IV.2.19': 'coherent-completion', 'IV.1.1': 'models', 'IV.1.2': 'models', 'IV.1.3': 'models', 'IV.1.4': 'models', 'IV.1.5': 'models', 'IV.1.6': 'models', 'IV.1.7': 'models', 'IV.1.9': 'models', 'IV.1.10': 'models', 'IV.1.11': 'models', 'IV.2.1': 'jets', 'IV.2.3': 'jets', 'IV.2.21': 'jets', 'IV.2.23': 'jets', 'IV.2.25': 'jets', 'IV.2.26': 'jets'})
    formal_guides.update({'IV.1.13': 'pointed-germs', 'IV.1.14': 'center-adjunction', 'IV.1.22': 'cofinal-leray', 'IV.2.5': 'graded-pieces', 'IV.2.6': 'hypersurface-powers', 'IV.2.27': 'finite-topology', 'IV.2.28': 'formal-cohomology', 'IV.2.29': 'formal-kernel', 'IV.2.30': 'kernel-stabilization', 'IV.6.9': 'picard-completion'})
    extra_guides = {'IV.8.1': ('JETS_AND_AFFINE', 'defining-functions'), 'IV.8.8': ('JETS_AND_AFFINE', 'comparison-jet-lifting')}
    rows = []
    # Share module and source data between entries to keep the offline file small.
    modules, declarations = {}, {}
    for r in read("catalog"):
        if r["id"] not in preferred or r["status"] not in ("proved", "definition", "mathematics", "conditional", "partial"):
            continue
        key = r["id"]
        by_name = {x["name"]: x for x in r["lean_locations"]}
        selected = preferred.get(key, list(by_name))
        assert selected and all(labels[lang][key] for lang in labels), key
        loc = []
        for name in dict.fromkeys([*selected, *by_name]):
            x = by_name[name]
            mod = x["module"]
            assert x["file"] == mod.replace(".", "/") + ".lean", key
            i = modules.setdefault(mod, len(modules))
            loc.append(declarations.setdefault((name, i, x["line"]), len(declarations)))
        solution = r.get("appendix_solution") or {}
        rows.append(dict(id=key, chapter=r["chapter"], ja=labels["ja"][key],
                         en=labels["en"][key], title=r["title"], kind=r["kind"],
                         status=r["status"], scope=r["scope"], page=r["printed_page"],
                         pdf=r["pdf_page"], appendix=solution.get("pdf_page"),
                         ap=solution.get("printed_page"), loc=loc, preferred=len(selected)))
        if key in dynamics_guides:
            rows[-1].update(guide="CHAPTER_III", guideAnchor=dynamics_guides[key])
        if key in jet_affine_guides:
            rows[-1].update(guide="JETS_AND_AFFINE", guideAnchor=jet_affine_guides[key])
        if key in formal_guides:
            rows[-1].update(guide="FORMAL_SPACES", guideAnchor=formal_guides[key])
        if key in guides and key not in formal_guides:
            rows[-1]["guide"] = guides[key]
        if key in extra_guides:
            rows[-1].update(guide=extra_guides[key][0], guideAnchor=extra_guides[key][1])
        if r.get("scope_ja"):
            rows[-1]["scopeJa"] = r["scope_ja"]
        if r["status"] == "partial":
            assert r["remaining"] and r["scope_ja"], key
            rows[-1]["remaining"] = r["remaining"]
        if r.get("retired"):
            assert set(r["retired"]) <= set(by_name) and not set(r["retired"]) & set(selected)
            rows[-1]["retired"] = r["retired"]
        if r["external_inputs"]:
            rows[-1]["externalInputs"] = r["external_inputs"]
    assert all(set(table) == {r["id"] for r in rows} for table in labels.values())
    assert len(rows) == 742 and sum(r["preferred"] for r in rows) == 6552
    assert {r["id"] for r in rows} == preferred.keys()
    assert preferred["II.1.1"][0] == "SiegelMajorant.theorem_II_1_1"
    assert sorted(r["id"] for r in rows if r["status"] == "conditional") == []
    assert sorted(r["id"] for r in rows if r["status"] == "partial") == ['III.3.6', 'IV.2.22', 'IV.2.6', 'IV.3.2', 'IV.3.3', 'IV.3.4', 'IV.3.5', 'IV.3.6', 'IV.3.7', 'IV.3.8', 'IV.3.9', 'IV.6.14', 'IV.6.2', 'IV.6.3', 'IV.6.4', 'IV.6.6', 'IV.6.7', 'IV.6.8', 'IV.8.1', 'IV.8.13', 'IV.8.3', 'IV.8.5', 'IV.8.7', 'V.3.4']
    # This standalone theorem has no lecture number or printed page.
    extra = read("riemann-supplement")
    api = {x["name"]: x for x in read("api")}
    loc = []
    for name in extra["lean_declarations"]:
        x = api[name]
        i = modules.setdefault(x["module"], len(modules))
        loc.append(declarations.setdefault((name, i, x["line"]), len(declarations)))
    rows.append(dict(extra, loc=loc, preferred=1, scopeJa=extra["scope_ja"]))
    # The Oka library has its own module names and no ANNS page numbers.
    selected_oka = read("oka-selected")
    assert len(selected_oka) == 23
    for r in selected_oka:
        x, = r["lean_locations"]
        assert r["id"] == x["module"] and x["file"] == r["id"].replace(".", "/") + ".lean"
        assert x["name"].split(".")[-1] in (ROOT / x["file"]).read_text(encoding="utf-8").splitlines()[x["line"]-1]
        i = modules.setdefault(x["module"], len(modules))
        k = declarations.setdefault((x["name"], i, x["line"]), len(declarations))
        rows.append(dict(r, loc=[k], preferred=1, scopeJa=r["scope_ja"]))
    assert len({r["id"] for r in rows}) == len(rows)
    # A printed equation number in parentheses is distinct from a numbered result.
    supplements = read("chapter-iii-supplement")
    formulas = {}
    for n, parent in [(164, 57), (165, 65), (166, 70), (167, 70), (168, 71),
                      (169, 73), (170, 79), (171, 80), (149, 21), (172, 96), (173, 99),
                      (174, 102), (175, 103), (176, 105), (177, 106), (178, 106),
                      (179, 106), (180, 107), (181, 108), (182, 110), (183, 109),
                      (184, 109), (185, 110), (186, 110)]:
        part = supplements[f"III.2.({n})"]
        suffix = {164: '.GradientGraph.formula_164',
                  168: '.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.formula_168',
                  171: '.formula_171_finite',
                  172: '.RegularIntegration.Param.computes',
                  173: '.ComplexGeometry.AnalyticGeometry.Integration.Lelong.formula_173',
                  175: '.ComplexGeometry.AnalyticGeometry.Siu.formula_175'}.get(n, f".formula_{n}")
        name, = (s for s in part["lean_declarations"] if s.endswith(suffix))
        x = api[name]
        formulas[n] = dict(parent=f"III.2.{parent}", name=name, module=x["module"],
                           file=x["file"], line=x["line"], pdf=part["pdf_page"])
    for n, parent, short in [(197, 'III.2.141', 'formula_197_integral'), (219, 'III.Ex.2', 'formula_219'),
                             (220, 'III.Ex.2', 'formula_220'), (246, 'III.2.209', 'equation_246'),
                             (196, 'III.2.141', 'formula_196_integral'),
                             (198, 'III.2.142', 'formula_198'),
                             (199, 'III.2.142', 'formula_199_actual'),
                             (200, 'III.2.146', 'formula_200'),
                             (201, 'III.2.146', 'formula_201_geometric'),
                             (202, 'III.2.146', 'IntersectionCup.formula_202_integral'),
                             (203, 'III.2.146', 'IntersectionCup.formula_203_integral'),
                             (204, 'III.2.146', 'ComplexGeometry.CurveMass.formula_204_geometric'),
                             (218, 'III.2.161', 'quotient_218'),
                             (229, 'III.2.195', 'top_solve'),
                             (230, 'III.2.195', 'formula_230')]:
        part = supplements[f"III.2.({n})"]
        name, = (s for s in part["lean_declarations"] if s.endswith('.' + short))
        x = api[name]
        formulas[n] = dict(parent=parent, name=name, module=x["module"],
                           file=x["file"], line=x["line"], pdf=part["pdf_page"])
    surface, = (s for s in supplements['III.2.(168)']['lean_declarations'] if s.endswith('.SurfaceDescent.surface_168'))
    general = "ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.theorem_2_71"
    x = api[general]
    formulas[168]['general'] = dict(name=general, module=x['module'], file=x['file'], line=x['line'])
    x = api[surface]
    formulas[168]['surface'] = dict(name=surface, module=x['module'], file=x['file'], line=x['line'])
    monomial, = (s for s in supplements['III.2.(168)']['lean_declarations'] if s.endswith('.Monomial.monomial_2_71'))
    x = api[monomial]
    formulas[168]['monomial'] = dict(name=monomial, module=x['module'], file=x['file'], line=x['line'])
    for number, link in formulas.items():
        detail = supplements[f"III.2.({number})"]
        if detail['status'] != 'proved' or number in (168, 172, 173, 175, 202, 203, 204):
            link.update(status=detail['status'], scope=detail['scope_en'], scopeJa=detail['scope_ja'],
                        remaining=detail.get('remaining', ''), inputs=detail.get('external_inputs', []))
    # The notes place equation (187) on p. 465, one page into Theorem III.2.113.
    estimate, = (row for row in rows if row['id'] == 'III.2.113')
    name = 'ANNS.ChapterIII.MetricRegularization.estimate_187'
    x = api[name]
    assert declarations[name, modules[x['module']], x['line']] in estimate['loc']
    formulas[187] = dict(parent=estimate['id'], name=name, module=x['module'],
                         file=x['file'], line=x['line'], pdf=483)
    if estimate['status'] == 'conditional':
        formulas[187].update(status='conditional', scope=estimate['scope'], scopeJa=estimate['scopeJa'],
                            remaining='', inputs=estimate['externalInputs'])
    notes = read("lecture-index")
    # A pinned search must lead to a declaration listed in that exact row.
    rows_by_id = {r["id"]: r for r in rows}
    decl_items = list(declarations)
    assert len(notes["suspensionPins"]) == 28
    assert len(notes["resolutionPins"]) == 413
    for pin in notes["suspensionPins"] + notes["resolutionPins"]:
        row = rows_by_id[pin["id"]]
        mod = modules[pin["import_module"]]
        assert any(decl_items[i][:2] == (pin["declaration"], mod) for i in row["loc"])
        assert set(pin["queries"]) <= set(notes["keywords"][pin["id"]])
    assert len(notes['references']) == 135 and len(notes['equations']) == 395
    for ref in notes['references']:
        if ref['kind'] in ('Question', 'Problem', 'Conjecture'):
            assert ref['status'] == 'notes' and ref['id'] not in preferred and not ref['loc']
    references = {r['id'] for r in notes['references']}
    assert len(references) == 135 and len(references | preferred.keys()) == 877
    assert {f'II.1.{n}' for n in range(1, 8)} <= (references | preferred.keys())
    assert {'II.1.1', 'IV.8.13', 'V.4.6'} <= preferred.keys()
    assert preferred['IV.8.13'][0] == 'ANNS.ChapterIV.SmoothCurve.theorem_8_13'
    assert preferred['V.4.6'][0] == 'ANNS.ChapterV.theorem_4_6'
    assert not ({r['id'] for r in rows} & {r['id'] for r in notes['references']})
    assert all(not r["loc"] and r["status"] in {"notes","external"} for r in notes["references"])
    index = dict(**notes, rows=rows, modules=list(modules), declarations=list(declarations), formulas=formulas)
    data = json.dumps(index, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    return (ROOT / "scripts/search_template.html").read_text(encoding="utf-8").replace("@ROWS@", data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    target = DOCS / "search.html"
    output = render()
    if args.check:
        if target.read_text(encoding="utf-8") != output:
            raise SystemExit("Search index is out of date. Run python3 scripts/search_index.py")
    else:
        target.write_text(output, encoding="utf-8", newline="\n")
    print("ANNS I–V, 742 entries, 6,552 selected citations + compact Riemann surface supplement + 23 Oka entries")
