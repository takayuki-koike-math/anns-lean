# Contributing

## Report a discrepancy

Give the number in ANNS v1.2, the fully qualified Lean declaration name and the Git commit. Identify the hypothesis, conclusion or proof step that needs review. A minimal Lean example helps reproduce a build problem.

## Update the library

Use the [fixed toolchain](lean-toolchain) and [pinned dependencies](lake-manifest.json). Keep reusable mathematics in descriptive modules and provide an entry point under `ANNS.ChapterI`, `ANNS.ChapterII` or `ANNS.ChapterIII` with the source number. Give clauses descriptive suffixes when a single theorem does not express the whole result.

Items labelled *Question* or *Problem* in the notes stay in the index as references to the original text only. Please keep proposed answers, related proof attempts and links to them out of the repository. This policy leaves independent research and publication entirely to the researchers involved.

Before marking an item `proved` (displayed as **Lean-checked**), compare every hypothesis and conclusion with the recorded ANNS version. Document changes of representation, universe restrictions and stronger or weaker assumptions. Use `partial` for omitted clauses or other scope limitations. Register any external mathematical inputs under the [assumptions policy](docs/ASSUMPTIONS.md). Use `conditional` only when a registered, source-approved result is passed explicitly as a theorem parameter. List every use on the dependent entries. Do not replace absent proofs with placeholders or global axioms.

The `mathematics` status is used for the mathematical statements of III.1.37. Keep its narrower scope visible in both languages. For the bundled Oka sources, keep the [source record](docs/CHAPTER_III_SOURCES.json), [attribution](docs/THIRD_PARTY_NOTICES.md) and [import list](Oka.lean) in sync. Check for an existing Oka result before adding a new proof.

Update [coverage](docs/coverage.json) and the [selected declarations](docs/entrypoints.json) as appropriate. When the numbered scope changes, update the English and Japanese topic labels, the linked tables, the search generator and the example tests together. Run the following checks from the repository root.

```sh
python3 scripts/build_index.py
python3 scripts/search_index.py
python3 scripts/build_index.py --check
python3 scripts/search_index.py --check
python3 scripts/verify.py
```

The numbered inventory is generated independently of coverage. Only the optional inventory extraction step requires the source PDF, `pypdf` and `pdftotext`. The library builds and the catalog checks run without the PDF.
