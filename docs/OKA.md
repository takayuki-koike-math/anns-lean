# Oka–Cartan and coherence in Lean

[日本語](OKA.ja.md) · [Cartan examples](../Examples/OkaCartan.lean) · [Grauert examples](../Examples/OkaGrauert.lean) · [Hypercohomology](../Examples/OkaHyper.lean) · [Base change in all degrees](../Examples/OkaGeneric.lean) · [Top degree and interpolation](../Examples/OkaBaseChange.lean) · [23 selected results](OKA_INDEX.md) · [Source hashes](OKA_SOURCES.json)

## First import

Use [Lean 4.37.0-rc1](../lean-toolchain). In your project's `lakefile.toml`, add the dependency below, or change the revision of your existing `anns` dependency. The package includes both libraries. Keep a single copy of Oka in the project. The [manifest](../lake-manifest.json) lists the matching mathlib revision.

```toml
[[require]]
name = "anns"
git = "https://github.com/takayuki-koike-math/anns-lean.git"
rev = "v0.65.0"
```

Save this as `Quick.lean` in the project root.

```lean
import Oka.GrauertLocalNormalization

#check Oka.Stein.IsStein.cartan
#check Oka.Stein.Thickening.cartan
#check Oka.Grauert.Normalize.oka_three
#check Oka.Grauert.grauert_hausdorff
```

Run the following from that directory. Keep the resulting `lake-manifest.json`. To reproduce the [earlier Oka 0.640.0 snapshot](https://github.com/takayuki-koike-math/anns-lean/tree/2a9e5f11f6cc0aded3144e4ce6e7743c00db2b62), set `rev` to `"2a9e5f11f6cc0aded3144e4ce6e7743c00db2b62"`.

```sh
lake update anns
lake exe cache get
lake build Oka.GrauertLocalNormalization
lake env lean Quick.lean
```

The package name is `anns`. Lean imports use the capitalized name `Oka`. The module above brings in 801 Oka modules. For Cartan A and B alone, build and import [Oka.SteinCartan](../Oka/SteinCartan.lean).

## Hypercohomology of complexes

Oka 0.1135.0 adds five results for complexes. Existing imports from v0.60.0, including those for base change of coherent sheaves, remain available. The five imports below correspond in order to the five declarations.

```lean
import Oka.HyperGrauert
import Oka.HyperFlatBaseChange
import Oka.HyperSemicontinuity
import Oka.HyperDiscSample
import Oka.HyperArrowOpen

#check Oka.Grauert.Ringed.IsComplexSpace.hyper_grauert
#check Oka.Grauert.AnalyticSpace.Cohomology.flat_hyperChange
#check Oka.Grauert.AnalyticSpace.Cohomology.fibre_jump
#check Oka.Grauert.AnalyticSpace.Cohomology.finite_disc_test
#check Oka.Grauert.AnalyticSpace.Cohomology.derived_failure
```

[**Coherence of derived direct images**](../Oka/HyperGrauert.lean#L55). Let `f : X ⟶ Y` be a proper holomorphic map of complex spaces with `X` Hausdorff. For a bounded-below derived object `K` with coherent cohomology sheaves, `hyper_grauert` gives coherence of every cohomology sheaf of the derived direct image. No termwise coherence assumption on a representative is needed.

For the other four results, take a holomorphic map `f : X ⟶ Y` of [complex analytic spaces](../Oka/AnalyticSpace.lean) and a bounded-below complex `K` of coherent sheaves on `X`. Assume `f` is proper on the support of each term.

- [**Flat base change**](../Oka/HyperFlatBaseChange.lean#L35). For a Cartesian square with a flat base change map `Z ⟶ Y`, the hypercohomology comparison is an isomorphism in every degree. The terms of `K` need not be flat.
- [**Analytic jump loci**](../Oka/HyperSemicontinuity.lean#L67). Assume every term is flat over the base. For any degree `n` and nonnegative integer `r`, the points where the fibre hypercohomology in degree `n` has dimension at least `r` form an analytic subset, even on a nonreduced base.

For the last two results, assume in addition that the images of the supports form a locally finite family on the base. The predicate `ProperTerms` combines this condition with coherence of each term and properness on each support.

- [**Finite disc test**](../Oka/HyperDiscSample.lean#L71). Assume each term is flat over the base along the fibre at `y`. In any neighbourhood of `y`, one finite family of holomorphic discs centred at `y` suffices in every degree to test whether specialization is an isomorphism after pullback to every disc centred there. This does not assert that the comparison on the original base is an isomorphism.
- [**Failure of fibrewise isomorphism**](../Oka/HyperArrowOpen.lean#L58). For a morphism `K ⟶ L`, assume both complexes satisfy `ProperTerms` and every term of both is flat over the base. The locus where the induced map on fibre hypercohomology fails to be an isomorphism in at least one degree is analytic.

From the ANNS repository root, run the [example](../Examples/OkaHyper.lean) to inspect the five signatures and their axiom dependencies and check an application of `hyper_grauert`.

```sh
lake build Oka.HyperGrauert Oka.HyperFlatBaseChange Oka.HyperSemicontinuity Oka.HyperDiscSample Oka.HyperArrowOpen
lake env lean Examples/OkaHyper.lean
```

## Base change in all degrees

Let `f : X ⟶ Y` be a holomorphic map of [complex analytic spaces](../Oka/AnalyticSpace.lean) and `M` a coherent sheaf on `X`. Suppose `f` is proper on the support of `M`. There are two ways to find a base where cohomology commutes with every further analytic base change.

```lean
import Oka.GenericCohomologyTheorem
import Oka.GenericCohomologyPieces
import Oka.GenericCohomologyLayers

#check Oka.Grauert.AnalyticSpace.Cohomology.Generic.generic
#check Oka.Grauert.AnalyticSpace.Cohomology.Generic.strata
#check Oka.Grauert.AnalyticSpace.Cohomology.Generic.on_base
```

- **[On a dense open set](../Oka/GenericCohomologyTheorem.lean#L47)**. Assume `Y` is reduced. There is an analytic subset `E` with dense complement `U`. Over `U`, `M` is flat over the base and all `R^q f_* M` are locally free, with ranks equal to the corresponding fibre cohomology dimensions. For every `i : Z ⟶ Y` with image in `U`, the canonical comparison is an isomorphism in every degree. The same `E` works for all `q` and `i`.
- **[On each stratum](../Oka/GenericCohomologyPieces.lean#L36)**. Even for a nonreduced base, `strata` gives connected smooth strata with the frontier condition. Pull the family and coefficients back to one stratum. Its map `i` satisfies [`OnBase`](../Oka/GenericCohomologyRestriction.lean#L22) at every point, so [`on_base`](../Oka/GenericCohomologyLayers.lean#L34) gives flatness of the pulled-back sheaf over the stratum, local freeness of its higher direct images and compatibility with every further base change. This concerns the family over the stratum. The first comparison along `i` can fail to be an isomorphism.

The [examples](../Examples/OkaGeneric.lean) extract the two comparison statements. Run them from the ANNS repository root.

```sh
lake build Oka.GenericCohomologyTheorem Oka.GenericCohomologyPieces Oka.GenericCohomologyLayers
lake build Oka.RelativeFlatnessTheorem Oka.SmoothLocusSingular
lake env lean Examples/OkaGeneric.lean
```

## Top-degree base change and interpolation

The following results from Oka 0.750.0 apply to [analytic spaces](../Oka/AnalyticSpace.lean). Their underlying spaces are locally compact, Hausdorff and second countable. Nilpotents are allowed. Let `M` be a coherent module on `X` and let `f : X ⟶ Y` be holomorphic and proper on the support of `M`.

```lean
import Oka.TopDegreeUniversal
import Oka.TopDegreeThickInterpolation

#check Oka.Grauert.AnalyticSpace.TopDegree.base_change
#check Oka.Grauert.AnalyticSpace.TopDegree.thick_interpolate
```

- **[Top-degree base change](../Oka/TopDegreeUniversal.lean)**. For a pullback square with `k : Z ⟶ Y`, let `j : X ×_Y Z ⟶ X` and `g : X ×_Y Z ⟶ Z` be the projections. If `dim(Supp M ∩ f⁻¹(k(z))) ≤ q` for each `z ∈ Z`, the canonical map `k^* R^q f_* M → R^q g_* j^* M` is an isomorphism. No flatness hypothesis is required. The bound only gives this comparison in the indicated degree.
- **[Interpolation on infinitesimal fibres](../Oka/TopDegreeThickInterpolation.lean)**. Suppose `Y` is Stein and `E ⊆ Y` is closed and discrete. Assume `dim(Supp M ∩ f⁻¹(y)) ≤ q` at each `y ∈ E`. Choose any nonnegative integer `r(y)` at each such point. A single class in `H^q(X,M)` realizes any prescribed family of degree-`q` cohomology classes with the pulled-back coefficients on the infinitesimal fibres defined by `𝔪_y^(r(y)+1)`.

Run the [example](../Examples/OkaBaseChange.lean) from the ANNS repository root.

```sh
lake build Oka.TopDegreeUniversal Oka.TopDegreeThickInterpolation
lake env lean Examples/OkaBaseChange.lean
```

Two further entry points are [`Oka.Grauert.AnalyticSpace.PrincipalParts.changeIso`](../Oka/PrincipalPartsChange.lean), which identifies relative principal parts of a coherent module after arbitrary analytic base change, and [`Oka.Grauert.Ringed.IsComplexSpace.grauert_dimension`](../Oka/RingedDimensionTheorem.lean), which gives coherence, support containment and local dimension bounds for higher direct images under a proper holomorphic map with Hausdorff source.

## Which statement do I need?

- **Cartan A and B.** For a coherent module on a Hausdorff, locally compact, σ-compact Stein space, `(H.cartan hF).1` gives global generation and `(H.cartan hF).2 q hq` gives vanishing in degree `q > 0` for the underlying sheaf of abelian groups. The [examples](../Examples/OkaCartan.lean) show both projections. For a locally nilpotent thickening, use `D.cartan H hM`. For the right derived functor of sections, import [Oka.DerivedSectionsVanishing](../Oka/DerivedSectionsVanishing.lean) and use `Oka.Grauert.DerivedSections.stein`.
- **Oka’s three coherence theorems.** On an open subset of ℂⁿ use `Oka.AnalyticSheaf.oka_first`, [`oka_second`](../Oka/SecondCoherence.lean) and [`oka_third`](../Oka/ThirdCoherence.lean). The last two take a closed locally analytic subset. On a reduced Hausdorff analytic space, [`Normalize.oka_three`](../Oka/GrauertLocalNormalization.lean) returns coherence of the structure sheaf, the vanishing ideal of an analytic subset and the sheaf of weakly holomorphic functions on the space. The same file provides `Normalize.of_atlas` and `Normalize.direct_coherent` for normalization.
- **Grauert’s direct image theorem.** In the atlas presentation, `Oka.Grauert.grauert_hausdorff` assumes Hausdorff source and target and a proper map compatible with the thickenings. For spaces locally cut out by finitely many holomorphic equations, including nonreduced spaces, use [the following version](../Oka/RingedAnalyticTheorem.lean). It assumes a Hausdorff source and a proper holomorphic map. It gives coherence of every higher direct image, including degree zero, with no second-countability or fibre dimension bound. A separate variant imposes properness and separation on the support.

```lean
import Oka.RingedAnalyticTheorem

#check Oka.Grauert.Ringed.IsComplexSpace.grauert
#check Oka.Grauert.Ringed.IsComplexSpace.grauert_on_support
```

Build the last example with `lake build Oka.RingedAnalyticTheorem`. For a project pinned to **v0.55.0**, `import Oka.GrauertTheorem` already provides Cartan A and B, the three theorems on open sets and `Oka.Grauert.grauert` in the second-countable atlas setting.

## Using the ANNS definitions

The [Chapter III guide](CHAPTER_III.md) explains how to use [Oka’s second coherence theorem, III.2.163](../ANNS/ChapterIII/ComplexSecondCoherence.lean) and [Grauert’s direct image theorem, III.2.169](../ANNS/ChapterIII/ProperDirectImage.lean) on ANNS complex spaces. Both allow nonreduced spaces. The ANNS definition includes the Hausdorff and second-countability conditions, and III.2.169 uses the direct image functor of II.3.99. Cartan A and B are available through the Oka imports above. For the corresponding statements in ANNS, see [III.2.162 for domains](OKA_CARTAN_DOMAINS.ja.md) and [III.2.165 for Stein spaces](../Examples/OkaCartanSpaces.lean).

## Scope and verification

ANNS Lean v0.65.0 retains [all 4,276 Oka 0.1135.0 modules](OKA_SOURCES.json) from v0.64.0. [Chapter III](CHAPTER_III.md) uses 146 direct imports and 2,760 modules including their dependencies. The [root module](../Oka.lean) imports 1,211 modules directly. See the [list of sources used by Chapter III](CHAPTER_III_SOURCES.json). Each declaration has its own hypotheses. Correspondence with the notes requires separate review.

See the [verification record](VERIFICATION.md) for checks on the combined libraries in this release.
