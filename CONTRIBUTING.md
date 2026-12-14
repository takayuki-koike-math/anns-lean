# Contributing

Use the fixed toolchain and mathlib revision. Keep reusable mathematics in descriptive modules and provide an entry point under `ANNS.ChapterI`, `ANNS.ChapterII`, or `ANNS.ChapterIII` with the source number. Give clauses descriptive suffixes when a single theorem does not express the whole result.

Before marking an item `proved`, compare every hypothesis and conclusion with the recorded ANNS version. Document changed representations, universe restrictions, and weaker or stronger assumptions. Use `partial` for omitted clauses or other scope limitations. Use `conditional` only for a registered, source-approved external result passed explicitly as a theorem parameter; keep every use visible in the index. Do not replace absent proofs with placeholders or global axioms.

Edit `docs/coverage.json`, then run:

```sh
python3 scripts/build_index.py
python3 scripts/verify.py
```

The inventory is generated from the source PDF independently of coverage. A PDF is needed only when changing the inventory, not when building the Lean library. The optional extraction command requires `pypdf` and `pdftotext`; all other Python tools use the standard library.

New external mathematical inputs require the explicit policy in [ASSUMPTIONS.md](docs/ASSUMPTIONS.md), including a visible list on dependent entries. A newly admitted conclusion must never silently replace a previously proved theorem.
