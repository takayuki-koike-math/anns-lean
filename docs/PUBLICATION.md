# Release checklist

Use this checklist for [ANNS Lean](https://github.com/takayuki-koike-math/anns-lean) releases. The [verification record](VERIFICATION.md) describes the local checks for each version. A hosted CI run has its own status on GitHub.

1. Check the [source edition and hash](source.json), the [coverage totals](coverage-summary.json), and the [documented hypotheses](ASSUMPTIONS.md). Keep partial results and external projects distinct from the numbered entries covered by the release.
2. Update the Lake version, [citation metadata](../CITATION.cff), [English](../README.md) and [Japanese](../README.ja.md) guides, and the offline index. Preserve the [Apache 2.0 license](../LICENSE) and [third-party notices](THIRD_PARTY_NOTICES.md).
3. Follow the [catalog and search checks](../CONTRIBUTING.md). Open the [offline index](search.html) in both languages and compare the generated imports with the examples.
4. Build the changes in a separate checkout. Reuse compiled modules only when their sources, dependencies and build configuration match. Record the toolchain, dependency revisions, cache use and checks carried over. Run a clean build at major milestones such as chapter completion. Check the examples and the transitive axiom audit. Test a downstream Lake project pinned to this commit.
5. Associate the version tag with the verified commit. Check public access to the code and search index before linking them from the [lecture page](https://tkoike.com/lecture/komaba2026/?lang=en#notes).
