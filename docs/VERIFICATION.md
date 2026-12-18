# Verification of ANNS Lean v0.57.0

The [machine-readable record](../Verification/v0.57.0-2026-12-18.json) identifies the inputs and checks. See also [v0.56.0](VERIFICATION_056.md) and the [guide to the new theorem](RIEMANN.md).

## Scope of the checks on 18 December 2026

- Lean 4.37.0-rc1 checked all 33 new modules in a fresh directory, treating warnings as errors and disabling automatic implicit parameters. Only the three required Chapter I modules and pinned dependencies were reused for this step. The module sources in the release match the checked files byte for byte.
- The [separate test](../Verification/CheckTriangulation.lean) checks the statement at universe zero and collects the axioms of all 680 declarations under `ANNS.Riemann`, including generated auxiliaries. The [examples](../Examples/RiemannFinite.lean) derive finite sets of vertices and faces and a finite good cover.
- For the integrated build we reused the 5,553 unchanged ANNS modules and 3,229 Oka modules including the Oka root. Their source hashes, the toolchain and dependency revisions matched the previous release. We rebuilt the ANNS root and ran the combined axiom audit, the generated catalog checks, the integration test, the triangulation test and the new example. The unchanged examples and chapter-specific audits retain their earlier checks. This release used incremental verification. No full rebuild or separate kernel replay of the combined library was performed.
- The [axiom audit](../Verification/AxiomAudit.lean) checked 76,086 declarations under `ANNS` and 25,994 under `Oka`. Only `propext`, `Classical.choice` and `Quot.sound` occurred. This audit does not detect theorem arguments. The [assumptions guide](ASSUMPTIONS.md) lists the two remaining conditional numbered entries.
- The catalog contains 33,091 explicit declarations. The finder lists 483 numbered entries and one separate supplement for compact Riemann surfaces. The metadata and search checks passed. We tested both languages, links to the main declaration, the conditional filter and the supplementary result on desktop and mobile layouts.

## Reproduce the checks

Run these commands from the repository root with Git, Elan and Python 3.11 or later.

```sh
python3 scripts/verify.py --metadata-only
python3 scripts/search_index.py --check
lake exe cache get
lake build ANNS.Riemann.Triangulation
lake env lean -DautoImplicit=false -DwarningAsError=true Verification/CheckTriangulation.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Examples/RiemannFinite.lean
```

For the full library, examples and audits, run `python3 scripts/verify.py --jobs 1`.
