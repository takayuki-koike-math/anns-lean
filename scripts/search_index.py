"""Build an offline Chapter I finder from the checked catalog, without dependencies."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"


def read(name):
    return json.loads((DOCS / (name + ".json")).read_text(encoding="utf-8"))


def render():
    labels, preferred = read("chapter-i-ja"), read("entrypoints")
    english = read("chapter-i-en")
    assert set(english) == set(labels) and all(english.values())
    rows = []
    for r in read("catalog"):
        if r["chapter"] != "I":
            continue
        key = r["id"]
        by_name = {x["name"]: x for x in r["lean_locations"]}
        names = preferred.get(key, list(by_name))
        assert names and r["status"] in ("proved", "definition"), key
        locations = [[name, by_name[name]["module"], by_name[name]["file"], by_name[name]["line"]]
                     for name in names]
        solution = r.get("appendix_solution") or {}
        rows.append(dict(id=key, ja=labels[key], en=english[key], title=r["title"], kind=r["kind"],
                         status=r["status"], scope=r["scope"], page=r["printed_page"],
                         pdf=r["pdf_page"], appendix=solution.get("pdf_page"),
                         ap=solution.get("printed_page"), loc=locations))
    assert len(rows) == 243 and sum(len(r["loc"]) for r in rows) == 945
    data = json.dumps(rows, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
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
    print("Chapter I: 243 entries, 945 selected declarations")
