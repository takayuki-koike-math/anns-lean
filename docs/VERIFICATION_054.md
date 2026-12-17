# Verification of ANNS Lean v0.54.0

Local verification on 17 December 2026 used Lean 4.37.0-rc1 with the [pinned dependencies](../lake-manifest.json). The [previous verification](VERIFICATION_053.md) records the v0.53.0 baseline.

| Check | Result |
| --- | ---: |
| Compiled library modules, including both roots | 5,353 |
| Chapter III modules replayed by the kernel checker | 339 |
| Indexed ANNS declarations typechecked | 26,823 |
| Distinct Chapter III declarations at 45 numbers | 630 |
| Declarations for 14 supplementary references | 224 |
| Example files checked | 274 |
| Proof dependency tests | 63 |
| ANNS declarations audited | 65,936 |
| Oka declarations audited | 10,979 |
| Additional axioms | 0 |

[Verification report](../Verification/v0.54.0-2026-12-17.json) · [Build](../Verification/v0.54.0-build.log) · [Checks](../Verification/v0.54.0-checks.log) · [Kernel replay](../Verification/v0.54.0-replay.log)

## What was tested

The build ran in a separate directory with the pinned third-party packages and a copy of earlier build products for 5,106 unchanged modules. Their source files were matched against v0.53.0. The 244 new modules, `ANNS.ChapterIII` and the two library roots started without compiled outputs. Lake compiled 5,353 of the 5,353 library modules from source with warnings treated as errors.

`lake env leanchecker -v ANNS.ChapterIII` replayed all 339 modules under that prefix, including the root. The [previous release](VERIFICATION_053.md) records the kernel replay for the 900 unchanged Oka sources. The revised `Oka.lean` imports 25 of them directly. The current build and the axiom audit include both libraries.

A second directory started without any compiled ANNS or Oka files. Using only the pinned dependency cache, the [positive forms example](../Examples/PositiveForms.lean) built with 95 ANNS modules and no Oka modules.

A separate Lake project tested 74 snippets using a local path dependency, the matching compiled libraries and the same toolchain. These cover both root imports, the README and guide examples, all 45 §1 entries, five earlier entries and all 14 supplemental references. The command-line lookup and offline index agreed on all 631 citations at the 45 numbers. III.1.20 and III.1.22 share one declaration.

The [source catalog check](../Verification/Catalog.lean) includes 852 distinct declarations from the §1 snapshot. The numbered index retains two earlier declarations at III.1.18 as well. The 63 source dependency checks examine required and excluded dependencies in specific proofs.

The [axiom audit](../Verification/AxiomAudit.lean) permits `propext`, `Classical.choice` and `Quot.sound`. [Chapter III](../Verification/ClosureAudit.lean) also checks the dependencies of proofs, definitions and inductive constructors. The formal statements use the hypotheses in their types. Their correspondence with [ANNS](source.json) requires separate mathematical review.

## Reproduce the checks

Use Git, Elan and Python 3.11 or later. In a fresh checkout, run

```sh
python3 scripts/verify.py --metadata-only
python3 scripts/search_index.py --check
lake exe cache get
lake build --wfail
python3 scripts/verify.py --skip-build --jobs 3
lake env leanchecker -v ANNS.ChapterIII
```

For a smaller test, see [the targeted builds](CHAPTER_III.md). To replay an individual module after building, run `lake env leanchecker -v ANNS.ChapterIII.OkaFirst`. Hosted CI has its own status.
