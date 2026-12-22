# Updating the library

[ANNS Lean](../README.md) uses `main` for development and version tags for releases. Record the commit when running checks or citing the library.

1. Review the [source edition](source.json), [coverage totals](coverage-summary.json) and [assumptions](ASSUMPTIONS.md). Keep partial results clearly labelled. Keep entries marked *Question* or *Problem* in the notes as references to the original text only.
2. Align the [citation metadata](../CITATION.cff), [English](../README.md) and [Japanese](../README.ja.md) guides, and [offline index](search.html). Preserve the [Apache 2.0 license](../LICENSE) and [third-party notices](THIRD_PARTY_NOTICES.md).
3. Follow the [catalog instructions](../CONTRIBUTING.md) and [verification procedure](VERIFICATION.md). Compare the generated imports with the examples. Test both languages and the chapter and status filters.
4. Verify that updated documentation, examples and search results point to the intended files. In a separate Lake project, test the imports and save the resolved revision in the manifest.
