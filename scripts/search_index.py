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
    rows = []
    # Share module and source data between entries to keep the offline file small.
    modules, declarations = {}, {}
    for r in read("catalog"):
        if r["status"] not in ("proved", "definition", "mathematics", "conditional"):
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
        if r.get("scope_ja"):
            rows[-1]["scopeJa"] = r["scope_ja"]
        if r["external_inputs"]:
            rows[-1]["externalInputs"] = r["external_inputs"]
    assert all(set(table) == {r["id"] for r in rows} for table in labels.values())
    assert len(rows) == 547 and sum(r["preferred"] for r in rows) == 5165
    assert {r["id"] for r in rows if r["status"] == "conditional"} == {'III.2.55', 'III.2.57', 'III.2.71', 'III.2.72', 'III.2.88', 'III.2.96', 'III.2.98', 'III.2.99', 'III.2.103', 'III.2.113'}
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
        suffix = ".formula_171_finite" if n == 171 else f".formula_{n}"
        name, = (s for s in part["lean_declarations"] if s.endswith(suffix))
        x = api[name]
        formulas[n] = dict(parent=f"III.2.{parent}", name=name, module=x["module"],
                           file=x["file"], line=x["line"], pdf=part["pdf_page"])
    index = dict(rows=rows, modules=list(modules), declarations=list(declarations), formulas=formulas)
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
    print("Chapters I–III: 547 entries, 5,165 selected citations + compact Riemann surface supplement + 23 Oka entries")
