# Verification for v0.58.0

[Machine-readable record](../Verification/v0.58.0-2026-12-18.json) · [Oka source hashes](OKA_SOURCES.json) · [Checks for v0.57.0](VERIFICATION_057.md)

## Scope

This release adds 243 modules from the verified Oka 0.750.0 snapshot. All 3,228 existing Oka implementation files and the 5,587 ANNS library files, including the Riemann surface supplement, match v0.57.0 byte for byte. The new `Oka.lean` retains all earlier public imports. Chapter III still imports 54 Oka modules directly and 984 including their dependencies.

The Oka snapshot passed a separate Lake check and an offline check of 4,223 modules and 756 README examples. Those counts describe the upstream snapshot, including its own tests. We checked its source manifest, matched the 3,471 Oka implementation files and the root module to the distributed sources, and compared Lean, compiler options and dependency revisions.

## Checks in the combined package

We used an isolated environment and reused compiled modules with matching sources. We recompiled the Oka root, checked the [Cartan](../Examples/OkaCartan.lean), [Grauert](../Examples/OkaGrauert.lean) and [base change](../Examples/OkaBaseChange.lean) examples, and tested `import ANNS` together with `import Oka`. Each of the [13 selected results](OKA_INDEX.md) also passed a separate direct import, `#check` and `#print axioms`. The two language versions of the finder use the same declaration links.

The [axiom audit](../Verification/AxiomAudit.lean) scanned 76,086 ANNS declarations and 27,171 Oka declarations. All used only a subset of `propext`, `Classical.choice` and `Quot.sound`. Explicit hypotheses remain part of the statements. In particular, [III.2.55 and III.2.57](ASSUMPTIONS.md) remain conditional. The audit checks Lean dependencies and leaves the comparison with the lecture notes to mathematical review.

This was an incremental check. We did not perform a fresh build or a separate kernel replay of the entire combined package. The checks archive contains the snapshot reports, import and audit logs, the source manifest and the SHA-256 hashes of the release files. To repeat the metadata and finder checks, run the following in the repository root.

```sh
python3 scripts/verify.py --metadata-only
python3 scripts/search_index.py --check
```
