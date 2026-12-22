# Verification of ANNS Lean v0.53.0

Local verification on 17 December 2026 used Lean 4.37.0-rc1 with the [pinned dependencies](../lake-manifest.json). The [previous verification](VERIFICATION_052.md) records the v0.52.0 baseline.

| Check | Result |
| --- | ---: |
| Compiled library modules, including both roots | 5,109 |
| Oka and Chapter III modules replayed by the kernel checker | 996 |
| Indexed ANNS declarations typechecked | 25,328 |
| Chapter III declarations at 21 numbers | 211 |
| Example files checked | 268 |
| ANNS declarations audited | 63,519 |
| Oka declarations audited | 10,979 |
| Additional axioms | 0 |

[Verification report](../Verification/v0.53.0-2026-12-17.json) · [Build](../Verification/v0.53.0-build.log) · [Checks](../Verification/v0.53.0-checks.log) · [Kernel replay](../Verification/v0.53.0-replay.log)

## What was tested

The full build ran in a separate directory. It reused the pinned dependency packages and build products for 4,115 unchanged ANNS modules after matching their sources with the clean v0.52.0 build. The 92 new ANNS modules, 900 Oka modules and two library roots started without compiled outputs. All 994 were built with warnings treated as errors. `lake env leanchecker -v Oka ANNS.ChapterIII` then replayed all 901 Oka modules (including the root) and all 95 Chapter III modules (including the three previously published modules). The top-level `ANNS` import list was checked by the build and the external project.

A second directory started with no compiled ANNS or Oka files. With the pinned third-party dependency cache, the [first coherence example](../Examples/FirstCoherence.lean) required only 11 ANNS modules and 29 Oka modules. The local algebra and selected-variable examples then passed in that directory.

A separate Lake project used a local path dependency on this source version, with matching compiled modules and pinned dependencies. It tested the README and guide examples, both root imports and the short snippets from all 21 Chapter III numbers plus five earlier entries. The CLI and offline finder agreed on all 211 new declaration names.

The [axiom audit](../Verification/AxiomAudit.lean) permits `propext`, `Classical.choice` and `Quot.sound`. [Chapter III](../Verification/ClosureAudit.lean) also checks the dependencies of proofs, definitions and inductive constructors. The formal statements use the hypotheses in their types. Their correspondence with [ANNS](source.json) requires separate mathematical review.

## Reproduce the checks

Use Git, Elan and Python 3.11 or later. In a fresh checkout, run

```sh
python3 scripts/verify.py --metadata-only
python3 scripts/search_index.py --check
lake exe cache get
lake build --wfail
python3 scripts/verify.py --skip-build --jobs 4
```

For a smaller test, see [the targeted builds](CHAPTER_III.md). To replay an individual module after building, run `lake env leanchecker -v ANNS.ChapterIII.OkaFirst`. Hosted CI has its own status.
