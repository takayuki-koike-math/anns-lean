# ANNS Lean

Find a Lean 4 proof by its number in Takayuki Koike’s [*Complex Analytic Geometry and Dynamics on Analytic Neighborhood Spaces*](https://tkoike.com/lecture/komaba2026/?lang=en#notes) (ANNS, v1.2).

[日本語](README.ja.md) · [Chapter I by number](docs/CHAPTER_I_LOOKUP.en.md) · [Search in your browser](#search) · [Assumptions](docs/ASSUMPTIONS.md) · [Verification](docs/VERIFICATION.md)

## Chapter I

The v0.49.0 snapshot covers **236 numbered entries and 7 end exercises**. Of these 243 entries, 230 have proofs checked by Lean and 13 are definitions or conventions. The count includes all 77 mini-exercises. Coverage is by numbered statement under its documented hypotheses. It does not extend to every unnumbered claim or every proof in the notes.

| ANNS | Topic | Checked example |
| --- | --- | --- |
| [I.7.37](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=126) | Topological complex line bundles and the first Chern class | [LineChern](Examples/LineChern.lean) |
| [I.9.3](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=219) | A positive harmonic function on the plane is constant | [OneSidedLiouville](Examples/OneSidedLiouville.lean) |
| [I.9.5](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=221) | The Lelong–Poincaré formula in one variable | [LelongPoincare](Examples/LelongPoincare.lean) |

Start with [Mini-Exercise I.9.3](ANNS/ChapterI/PositiveHarmonic.lean). The [second solution on p. 854](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=872) uses a harmonic conjugate and Liouville’s theorem. The Lean proof uses an exponential to obtain a bounded entire function. Its intermediate result works for any real lower bound.

```lean
import ANNS.ChapterI.PositiveHarmonic

#check ANNS.OneVariable.mini_exercise_9_3
#check ANNS.OneVariable.harmonic_lower_bound
```

## Search

Open the [numbered table](docs/CHAPTER_I_LOOKUP.en.md) and use your browser’s Find command. For interactive search, download [the standalone index](docs/search.html) with GitHub’s **Download raw file** button and open it locally. The index opens in English. Select **日本語** to switch languages. Search by number, English or Japanese topic, or Lean name. The index works offline. Links to the PDF and GitHub require a connection.

From a checkout with Python 3.11 or later, run the following commands to get the hypotheses, the source lines or a short Lean snippet.

```sh
python3 scripts/lookup.py I.7.37
python3 scripts/lookup.py I.9.3 --lean
python3 scripts/lookup.py I.Ex.6 --lean
```

[Chapters II and III](docs/ROADMAP.md) are in progress. The [catalog](docs/coverage-summary.json) distinguishes partial results, open entries and the separate Siegel project. Check the assumptions before reuse. For instance, I.7.37 assumes triangulability.

## Build and reuse

The [toolchain](lean-toolchain) selects Lean 4.37.0-rc1. [Lake](lake-manifest.json) locks mathlib and its dependencies. With Git, Elan and Python 3.11+ installed, run inside the checkout:

```sh
lake exe cache get
python3 scripts/verify.py
```

To use ANNS in another Lake project, match the toolchain and add this dependency to its `lakefile.toml`. Replace the placeholder with the full commit ID of the version you checked. Run `lake update anns` and import the module you need.

```toml
[[require]]
name = "anns"
git = "https://github.com/takayuki-koike-math/anns-lean.git"
rev = "<full commit ID>"
```

## About this project

Takayuki Koike, the author of ANNS, initiated and directed this project. OpenAI Codex generated the Lean code using the lecture notes, their references and Koike’s guidance. The notes often gave enough detail for Codex to proceed without further instructions for individual proofs.

At the time of this snapshot, Koike could not yet read Lean code independently and relied on explanations from Codex to understand the formal statements, proofs and verification results.

**Lean-checked** means Lean verified a proof of the formal statement. Its correspondence with the notes requires separate review. Some proofs use additional arguments or follow a different route. Please report discrepancies with the ANNS number and Lean declaration.

## Citation and license

Takayuki Koike, *ANNS Lean*, v0.49.0 (2026). Please include the commit ID, item number in ANNS v1.2 and full Lean declaration name. See [citation metadata](CITATION.cff) and [contributing](CONTRIBUTING.md).

Copyright © 2026 Takayuki Koike. The software is licensed under the [Apache License 2.0](LICENSE). See [third-party notices](docs/THIRD_PARTY_NOTICES.md) for adapted code. The license does not cover the lecture notes or reference PDFs.
