# Oka–Cartan and coherence in Lean

[日本語](OKA.ja.md) · [Cartan examples](../Examples/OkaCartan.lean) · [Grauert examples](../Examples/OkaGrauert.lean) · [Base change and interpolation](../Examples/OkaBaseChange.lean) · [13 selected results](OKA_INDEX.md) · [Source hashes](OKA_SOURCES.json)

## First import

Use [Lean 4.37.0-rc1](../lean-toolchain). In your project's `lakefile.toml`, add the dependency below, or change the revision of your existing `anns` dependency. The package includes both libraries. Keep a single copy of Oka in the project. The [manifest](../lake-manifest.json) lists the matching mathlib revision.

```toml
[[require]]
name = "anns"
git = "https://github.com/takayuki-koike-math/anns-lean.git"
rev = "v0.59.0"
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

## Base change and interpolation

Oka 0.750.0 adds the following results for [analytic spaces](../Oka/AnalyticSpace.lean). Their underlying spaces are locally compact, Hausdorff and second countable. Nilpotents are allowed. Let `M` be a coherent module on `X` and let `f : X ⟶ Y` be holomorphic and proper on the support of `M`.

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

The [Chapter III guide](CHAPTER_III.md) explains how to use [Oka’s second coherence theorem, III.2.163](../ANNS/ChapterIII/ComplexSecondCoherence.lean) and [Grauert’s direct image theorem, III.2.169](../ANNS/ChapterIII/ProperDirectImage.lean) on ANNS complex spaces. Both allow nonreduced spaces. The ANNS definition includes the Hausdorff and second-countability conditions, and III.2.169 uses the direct image functor of II.3.99. Cartan A and B are available through the Oka imports above. Comparison with III.2.165 is pending.

## Scope and verification

This release includes the root and [all 3,471 modules of Oka 0.750.0](OKA_SOURCES.json). The 3,228 modules in Oka 0.640.0 remain unchanged, including the [984 used by Chapter III](CHAPTER_III_SOURCES.json). The 243 additions first appeared in v0.58.0. The ANNS index now covers 490 numbered entries. Each declaration has its own hypotheses. Correspondence with the notes requires separate review.

See the [verification record](VERIFICATION.md) for checks on the combined libraries in this release.
