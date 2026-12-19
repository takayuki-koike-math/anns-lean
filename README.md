# ANNS Lean

Find Lean 4 statements and proofs by their numbers in Takayuki Koike’s [*Complex Analytic Geometry and Dynamics on Analytic Neighborhood Spaces*](https://tkoike.com/lecture/komaba2026/?lang=en#notes) (ANNS, v1.2).

[日本語](README.ja.md) · [Chapter I](docs/CHAPTER_I_LOOKUP.en.md) · [Chapter II](docs/CHAPTER_II_LOOKUP.en.md) · [Chapter III](docs/CHAPTER_III_LOOKUP.en.md) · [Search](#search) · [Build and reuse](#build-and-reuse) · [Verification](docs/VERIFICATION.md)

## From positive currents to Serre duality and Hodge decomposition

**v0.62.0** adds **34 entries** to the [Chapter III guide](docs/CHAPTER_III.md). Coverage now runs through III.2.121, then continues with III.2.123–126 and selected later results. The compact shrinking criterion for Čech cohomology in III.2.122 remains outside this version.

- **III.2.96–113** cover [Siu decomposition](Examples/SiuPotentialComparison.lean) and [Hörmander’s estimate for singular metrics](Examples/SingularHormander.lean). The decomposition on curves needs no external theorem. In general, check the [additional hypotheses](docs/ASSUMPTIONS.md) for each result.
- **III.2.114–121** link [Dolbeault cohomology](Examples/DolbeaultComparison.lean) to [Kodaira vanishing](Examples/Kodaira.lean) and [Serre duality](Examples/CompactSerreDuality.lean). On a compact complex manifold of pure dimension, the duality map allows a finite locally free sheaf whose rank varies between components.
- **III.2.123–126** give the [Hodge decomposition](Examples/FlatHodgeDecomposition.lean) for a fixed unitary flat structure on a compact Kähler manifold of pure dimension. The decomposition is independent of the Kähler metric.
- **III.2.157, 162, 165 and 174** use ANNS notation for Stein spaces, [Cartan A and B on domains](Examples/OkaCartanDomains.lean) and [on Stein spaces](Examples/OkaCartanSpaces.lean), and [Cartan–Serre finiteness](Examples/CartanSerreFiniteness.lean).

[Download the v0.62.0 finder](https://github.com/takayuki-koike-math/anns-lean/raw/refs/tags/v0.62.0/docs/search.html) · [Search the lecture page](https://tkoike.com/lecture/komaba2026/?lang=en#lean) · [Check assumptions](docs/ASSUMPTIONS.md)

### Inspect the declarations

The first declaration gives the disk criterion for smooth reduction. The second is the [generic base change theorem](Examples/OkaGeneric.lean), available with the same import as in v0.60.0.

```lean
import ANNS.ChapterIII.HolomorphicDiskCriterion
import Oka.GenericCohomologyTheorem

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_criterion_smooth_reduction
#check Oka.Grauert.AnalyticSpace.Cohomology.Generic.generic
```

For the base change theorem, let the base be reduced and the map proper on the support of a coherent sheaf. On a dense open set all higher direct images are locally free and commute with every analytic base change into that set. The [stratified version](docs/OKA.md) applies after pulling the family back to a stratum.

## Hypercohomology of complexes

**Oka 0.1135.0** · [Five examples in Lean](Examples/OkaHyper.lean) · [Hypotheses and setup](docs/OKA.md#hypercohomology-of-complexes) · [23 selected Oka results](docs/OKA_INDEX.md)

For a proper holomorphic map of complex spaces with Hausdorff source, the derived direct image of a bounded-below object with coherent cohomology sheaves has coherent cohomology sheaves in every degree. Use `import Oka.HyperGrauert` for this result.

The other four results concern bounded-below complexes of coherent sheaves. The map must be proper on the support of each term. The results cover flat base change, analytic jump loci for the dimensions of fibre hypercohomology, a finite disc test for specialization and the locus where a map fails to induce a fibrewise isomorphism. The flatness and local finiteness hypotheses vary by theorem.

## Base change and interpolation

[Base change and interpolation in Lean](Examples/OkaBaseChange.lean)

Let `f` be proper on the support of a coherent sheaf `M`. Suppose the intersection of each fibre with that support has dimension at most `q` over the image of the new base. Then the canonical base change map in degree `q` is an isomorphism. The result allows nilpotents and requires no flatness assumption.

```lean
import Oka.TopDegreeUniversal
import Oka.TopDegreeThickInterpolation

#check Oka.Grauert.AnalyticSpace.TopDegree.base_change
#check Oka.Grauert.AnalyticSpace.TopDegree.thick_interpolate
```

The second result concerns interpolation over a closed discrete subset of a Stein base. The dimension bound is needed only there. Search for `base_change` or `thick_interpolate` in the [offline finder](docs/search.html).

## Triangulate a compact Riemann surface

Every compact Hausdorff Riemann surface admits a finite topological triangulation, including disconnected surfaces. Build just this result with `lake build ANNS.Riemann.Triangulation`.

```lean
import ANNS.Riemann.Triangulation

#check ANNS.Riemann.compact_riemann_triangulable
```

See the [proof and hypotheses](docs/RIEMANN.md) and [examples of finite triangulations and good covers](Examples/RiemannFinite.lean). Search for `compact_riemann_triangulable` in the [offline index](docs/search.html). This supplementary result is listed separately from the 547 ANNS entries.

## Oka–Cartan and coherence

**[Use Oka 0.1135.0 in your project](docs/OKA.md)** · [日本語](docs/OKA.ja.md) · [Cartan A and B in Lean](Examples/OkaCartan.lean) · [Grauert in Lean](Examples/OkaGrauert.lean)

The [4,276 Oka modules](docs/OKA.md) and their imports are unchanged from v0.61.0. Use `import Oka.GrauertLocalNormalization` for Cartan A and B, Oka’s three coherence theorems and Grauert’s direct image theorem in the atlas setting. Use `import Oka.RingedAnalyticTheorem` for complex spaces given by local equations.

For the **ANNS definitions** of complex spaces and direct images, build the two modules below with `lake build ANNS.ChapterIII.ComplexSecondCoherence ANNS.ChapterIII.ProperDirectImage`. The declarations give [Oka’s second coherence theorem](Examples/LocalGeometry.lean) and [Grauert’s direct image theorem](Examples/SingularAndFinite.lean), including nonreduced spaces.

```lean
import ANNS.ChapterIII.ComplexSecondCoherence
import ANNS.ChapterIII.ProperDirectImage

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_169
```

## Coverage in v0.62.0

| ANNS v1.2 | Lean-checked | Conditional | Definitions and notation | Total |
| --- | ---: | ---: | ---: | ---: |
| [Chapter I](docs/CHAPTER_I_LOOKUP.en.md) | 230 | 0 | 13 | 243 |
| [Chapter II, §§2–3 and end exercises](docs/CHAPTER_II_LOOKUP.en.md) | 100 | 0 | 27 | 127 |
| [Chapter III, §1](docs/CHAPTER_III.md) | 41 | 0 | 4 | 45 |
| [Chapter III, selected entries in §2](docs/CHAPTER_III.md) | 90 | 10 | 32 | 132 |
| **Total** | **461** | **10** | **76** | **547** |

The [offline finder](docs/search.html) lists 571 results, comprising 547 ANNS entries, one Riemann surface supplement and 23 Oka results. The separate [Chapter III supplement](docs/CHAPTER_III_SUPPLEMENT.md) links 66 formulas and five passages to Lean declarations. In the command-line lookup, `III.2.174` selects Cartan–Serre finiteness and `III.2.(174)` selects the formula for the Lelong number.

**Lean-checked** means Lean verified the formal statement under its stated hypotheses. **Conditional** marks ten numbered entries with additional inputs.

- III.2.55 assumes [real analytic triangulation](docs/ASSUMPTIONS.md#real-analytic-triangulation). III.2.56 starts with a given triangulation.
- III.2.57 and formula (164) use [resolution of a single germ](docs/ASSUMPTIONS.md#local-principal-resolution), which [follows](ANNS/ChapterIII/PrincipalizationGradient.lean) from [local principalization in III.2.71](docs/ASSUMPTIONS.md#local-principalization).
- III.2.72 assumes [resolution of singularities](docs/ASSUMPTIONS.md#desingularization-tower). III.2.96, 98, 99 and 103 use it for the general existence of integration currents. III.2.103 also uses [analyticity of upper level sets at positive rational thresholds](docs/ASSUMPTIONS.md#siu-rational-levels).
- The general converse in III.2.88 needs [local extension at singular points](docs/ASSUMPTIONS.md#singular-disk-criterion). The singular metric estimate in III.2.113 assumes [global regularization](docs/ASSUMPTIONS.md#global-regularization). The [smooth case](Examples/SingularHormander.lean) requires no such input.

Definitions may include comparison results. III.1.37 covers the mathematical statements around (135). The seven Siegel entries in Chapter II §1 belong to a separate project. See the [roadmap](docs/ROADMAP.md) for the remaining entries. Correspondence with the notes requires separate review. Please report discrepancies with the ANNS number and Lean declaration.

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
python3 scripts/lookup.py III.2.121 --lean --match Serre.duality
python3 scripts/lookup.py III.2.165 --lean --match theorem_2_165_B
python3 scripts/lookup.py III.2.174 --lean --match theorem_2_174
python3 scripts/lookup.py 'III.2.(174)' --lean --match formula_174
python3 scripts/lookup.py III.2.68 --lean --match index_two
python3 scripts/lookup.py 'III.2.(171)' --lean --match formula_171_finite
python3 scripts/lookup.py III.2.163 --lean --match theorem_2_163
python3 scripts/lookup.py III.2.169 --lean --match theorem_2_169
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
rev = "v0.62.0"
```

## About this project

Takayuki Koike, the author of ANNS, initiated and directed this project. OpenAI Codex generated the Lean code using the lecture notes, their references and Koike’s guidance. The notes often gave enough detail for Codex to proceed without further instructions for individual proofs.

At the time of this snapshot, Koike could not yet read Lean code independently and relied on explanations from Codex to understand the formal statements, proofs and verification results.

## Citation and license

Takayuki Koike, *ANNS Lean*, v0.62.0 (2026). Please include the commit ID, full Lean declaration name and ANNS v1.2 item number where applicable. See [citation metadata](CITATION.cff) and [contributing](CONTRIBUTING.md).

Copyright © 2026 Takayuki Koike. The software is licensed under the [Apache License 2.0](LICENSE). See [third-party notices](docs/THIRD_PARTY_NOTICES.md) for adapted code. The license does not cover the lecture notes or reference PDFs.
