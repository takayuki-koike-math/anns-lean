# ANNS Lean

Find Lean 4 statements and proofs by their numbers in Takayuki Koike’s [*Complex Analytic Geometry and Dynamics on Analytic Neighborhood Spaces*](https://tkoike.com/lecture/komaba2026/?lang=en#notes) (ANNS, v1.2).

[日本語](README.ja.md) · [Chapter I](docs/CHAPTER_I_LOOKUP.en.md) · [Chapter II](docs/CHAPTER_II_LOOKUP.en.md) · [Chapter III](docs/CHAPTER_III_LOOKUP.en.md) · [Search](#search) · [Build and reuse](#build-and-reuse) · [Verification](docs/VERIFICATION.md)

## Oka–Cartan and coherence

**[Use Oka 0.640.0 in your project](docs/OKA.md)** · [日本語](docs/OKA.ja.md) · [Cartan A and B in Lean](Examples/OkaCartan.lean) · [Grauert in Lean](Examples/OkaGrauert.lean)

The current branch includes all 3,228 Oka modules. For Cartan A and B, the three Oka coherence theorems and Grauert’s proper mapping theorem in the atlas setting, try `import Oka.GrauertLocalNormalization`. Use `import Oka.RingedAnalyticTheorem` for complex spaces given by local equations. Choose the [Oka dependency instructions](docs/OKA.md) for these additions. The v0.55.0 tag below remains the earlier ANNS release.

## Coverage in v0.55.0

| ANNS v1.2 | Lean-checked | Definitions and notation | Total |
| --- | ---: | ---: | ---: |
| [Chapter I](docs/CHAPTER_I_LOOKUP.en.md) | 230 | 13 | 243 |
| [Chapter II, §§2–3 and end exercises](docs/CHAPTER_II_LOOKUP.en.md) | 100 | 27 | 127 |
| [Chapter III, §1 (III.1.1–45)](docs/CHAPTER_III.md) | 41 | 4 | 45 |
| [Chapter III, §§2.1–2.3 (III.2.1–26)](docs/CHAPTER_III.md) | 20 | 6 | 26 |
| **Total** | **391** | **50** | **441** |

This release adds **III.2.1–26** on [complex manifolds, holomorphic vector bundles and Chern curvature](docs/CHAPTER_III.md). The [supplement](docs/CHAPTER_III_SUPPLEMENT.md) links 26 formulas and five passages to Lean declarations. These references are separate from the numbered entries.

Definitions may include comparison results. III.1.37 covers the mathematical statements around (135). The seven Siegel entries in Chapter II §1 belong to a separate project. See the [roadmap](docs/ROADMAP.md) for later sections of Chapter III.

**Lean-checked** means Lean verified a proof of the formal statement under its stated hypotheses. Correspondence with the notes requires separate review. Please report discrepancies with the ANNS number and Lean declaration.

## Check the signs on the projective line

[III.2.25](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=433) computes the degrees of the tautological line, its dual and the tangent bundle of ℙ¹. The complex orientation gives −1, 1 and 2, respectively.

```lean
import ANNS.ChapterIII.ProjectiveDegrees

open ANNS.ChapterIII.ComplexGeometry.LineDegree
open ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric

example : degree (integralC1 taut) = -1 ∧
    degree (integralC1 hyperplane) = 1 ∧ degree (integralC1 tangent) = 2 :=
  ⟨degree_taut, degree_dual, degree_tangent⟩
```

The [examples](Examples/ProjectiveDegrees.lean) also compare the winding number of a transition function with the integral of the normalized curvature and check positivity of the quotient metric in III.2.26. With Git and Elan installed, run the following in the repository root.

```sh
lake exe cache get
lake build ANNS.ChapterIII.ProjectiveDegrees
lake env lean Examples/ProjectiveDegrees.lean
```

## Try Hartogs’ theorem

[III.1.18–22](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=371) connect separate holomorphy with joint holomorphy, power series and the Cauchy–Riemann equations. The following example derives continuity without assuming it.

```lean
import ANNS.ChapterIII.SeparateAnalyticity

open ANNS.ChapterIII.Hartogs

example {n : ℕ} {D : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}
    (hD : IsOpen D) (hf : Separate D f) : ContinuousOn f D :=
  (hf.analytic hD).continuousOn
```

For a locally square-integrable weak solution, III.1.19 gives a unique holomorphic representative that agrees with the data almost everywhere. If the given function is continuous, it is itself holomorphic. See the [examples](Examples/SeparateAnalyticity.lean) and the [Chapter III guide](docs/CHAPTER_III.md).

To check the examples for Hartogs’ theorem, run the following commands.

```sh
lake exe cache get
lake build ANNS.ChapterIII.SeparateAnalyticity
lake env lean Examples/SeparateAnalyticity.lean
```

For a smaller first build, use `lake build ANNS.ChapterIII.PositiveForms` and `lake env lean Examples/PositiveForms.lean`. The [examples](Examples/PositiveForms.lean) include the volume formula in III.1.25.

## Use Oka’s first coherence theorem

For III.1.41 alone, build its dependencies and check this example.

```sh
lake exe cache get
lake build ANNS.ChapterIII.OkaFirst
lake env lean Examples/FirstCoherence.lean
```

[Theorem III.1.41, p. 388](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=406) gives coherence of the structure sheaf on any open subset of ℂⁿ. This example works in dimension zero as well.

```lean
import ANNS.ChapterIII.OkaFirst

open TopologicalSpace ANNS.ChapterIII ANNS.ChapterIII.Coherence

example (n : ℕ) (Ω : Opens (Fin n → ℂ)) : CoherentRing (holomorphicSheaf Ω) :=
  theorem_1_41 n Ω
```

[Chapter III](docs/CHAPTER_III.md) explains how the definition in III.1.36 connects to Oka’s theorem. All required Oka modules are included. You can also try [Weierstrass division and preparation](Examples/LocalAlgebra.lean), [spherical norms](Examples/SelectedVariables.lean) and [the strong Noetherian property](Examples/CoherentSheaves.lean).

## Examples

| ANNS | Topic | Lean example |
| --- | --- | --- |
| [I.7.37](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=126) | Topological complex line bundles and the first Chern class | [LineChern](Examples/LineChern.lean) |
| [I.9.3](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=219) | A positive harmonic function on the plane is constant | [OneSidedLiouville](Examples/OneSidedLiouville.lean) |
| [I.9.5](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=221) | The Lelong–Poincaré formula in one variable | [LelongPoincare](Examples/LelongPoincare.lean) |
| [II.3.65](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=289) | Resolutions by differential forms and currents with flat coefficients | [FlatSheafResolutions](Examples/FlatSheafResolutions.lean) |
| [II.3.73](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=296) | Integration on representatives with compact support | [CompactIntegrationFormula](Examples/CompactIntegrationFormula.lean) |
| [II.Ex.2](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=346) | Winding numbers and the existence of a holomorphic logarithm | [RefinedWinding](Examples/RefinedWinding.lean) |

For [Mini-Exercise I.9.3](ANNS/ChapterI/PositiveHarmonic.lean), the [second solution on p. 854](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=872) uses a harmonic conjugate and Liouville’s theorem. The Lean proof uses an exponential to obtain a bounded entire function. Its intermediate result works for any real lower bound.

```lean
import ANNS.ChapterI.PositiveHarmonic

#check ANNS.OneVariable.mini_exercise_9_3
#check ANNS.OneVariable.harmonic_lower_bound
```

For [Example II.3.73](ANNS/ChapterII/LocalDRIntegrationClass.lean), inspect the precise formula on representatives. The hypotheses include an oriented atlas and a compact exhaustion.

```lean
import ANNS.ChapterII.LocalDRIntegrationClass

#check ANNS.ChapterII.LocalDeRham.Supported.formula73_representative
```

Check each declaration’s type and [assumptions](docs/ASSUMPTIONS.md) before reuse. For example, I.7.37 assumes triangulability. Coverage concerns the numbered entries under their documented hypotheses. It does not extend to every unnumbered claim or every proof in the notes.

## Search

Search online on the [lecture page](https://tkoike.com/lecture/komaba2026/?lang=en#lean). For this exact version, download [the standalone index](docs/search.html) with GitHub’s **Download raw file** button and open it locally. Search by ANNS number, English or Japanese topic, or Lean declaration. The index opens in English. Select **日本語** to switch languages. Search works offline. Links to the PDF and GitHub require a connection.

With Python 3.11 or later, run these commands from the project root to find statements, source locations and usage examples before building Lean.

```sh
python3 scripts/lookup.py III.2.22 --lean --match proposition_2_22
python3 scripts/lookup.py III.2.25 --lean --match degree_tangent
python3 scripts/lookup.py 'III.2.(395)' --lean --match formula_395
python3 scripts/lookup.py III.1.18 --lean --limit 2
python3 scripts/lookup.py 'III.1.(120)' --lean --limit 2
python3 scripts/lookup.py III.1.41 --lean --limit 3
python3 scripts/lookup.py III.1.28 --lean --match division_on_cylinder
python3 scripts/lookup.py I.7.37
python3 scripts/lookup.py I.9.3 --lean
python3 scripts/lookup.py II.3.65 --lean --limit 3
python3 scripts/lookup.py II.3.73 --lean --match formula73_representative
python3 scripts/lookup.py II.Ex.2 --lean --match contour
```

## Build and reuse

The [toolchain](lean-toolchain) selects Lean 4.37.0-rc1. [Lake](lake-manifest.json) locks mathlib and its dependencies. With Git, Elan and Python 3.11+ installed, run the following commands in the checkout to build the library, check the catalog and examples, and audit the axioms.

```sh
lake exe cache get
python3 scripts/verify.py
```

To use ANNS in another Lake project, match the toolchain and add this dependency to its `lakefile.toml`. The version tag below selects this release. You can also pin the full commit ID. Run `lake update anns` and import the module you need.

```toml
[[require]]
name = "anns"
git = "https://github.com/takayuki-koike-math/anns-lean.git"
rev = "v0.55.0"
```

## About this project

Takayuki Koike, the author of ANNS, initiated and directed this project. OpenAI Codex generated the Lean code using the lecture notes, their references and Koike’s guidance. The notes often gave enough detail for Codex to proceed without further instructions for individual proofs.

At the time of this snapshot, Koike could not yet read Lean code independently and relied on explanations from Codex to understand the formal statements, proofs and verification results.

## Citation and license

Takayuki Koike, *ANNS Lean*, v0.55.0 (2026). Please include the commit ID, item number in ANNS v1.2 and full Lean declaration name. See [citation metadata](CITATION.cff) and [contributing](CONTRIBUTING.md).

Copyright © 2026 Takayuki Koike. The software is licensed under the [Apache License 2.0](LICENSE). See [third-party notices](docs/THIRD_PARTY_NOTICES.md) for adapted code. The license does not cover the lecture notes or reference PDFs.
