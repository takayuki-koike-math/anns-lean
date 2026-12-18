# Oka–Cartan and coherence in Lean

[日本語](OKA.ja.md) · [Cartan examples](../Examples/OkaCartan.lean) · [Grauert examples](../Examples/OkaGrauert.lean) · [Source hashes](OKA_SOURCES.json)

## First import

Use [Lean 4.37.0-rc1](../lean-toolchain). In your project's `lakefile.toml`, add the dependency below, or change the revision of your existing `anns` dependency. The package includes both libraries. Keep a single copy of Oka in the project. The [manifest](../lake-manifest.json) lists the matching mathlib revision.

```toml
[[require]]
name = "anns"
git = "https://github.com/takayuki-koike-math/anns-lean.git"
rev = "main"
```

Save this as `Quick.lean` in the project root.

```lean
import Oka.GrauertLocalNormalization

#check Oka.Stein.IsStein.cartan
#check Oka.Stein.Thickening.cartan
#check Oka.Grauert.Normalize.oka_three
#check Oka.Grauert.grauert_hausdorff
```

Run the following from that directory. Keep the resulting `lake-manifest.json` or replace `main` with the resolved commit ID to pin the version.

```sh
lake update anns
lake exe cache get
lake build Oka.GrauertLocalNormalization
lake env lean Quick.lean
```

The package name is `anns`. Lean imports use the capitalized name `Oka`. The module above brings in 801 Oka modules. For Cartan A and B alone, build and import [Oka.SteinCartan](../Oka/SteinCartan.lean). To load everything, build `Oka` and write `import Oka`.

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

## Scope and verification

Oka 0.640.0 adds 2,311 modules to the 917 already used by [ANNS Chapter III](CHAPTER_III_SOURCES.json). The ANNS index remains at 441 entries. Each declaration has its own hypotheses. An exact match to a particular ANNS statement requires separate review.

The standalone Oka snapshot passed a fresh Lake build and an offline check. We matched the root and all 3,228 module hashes, reused compiled modules with identical sources and pins, recompiled the root and checked both examples. Importing ANNS and Oka together passed the [axiom audit](../Verification/AxiomAudit.lean) for 71,683 ANNS and 25,994 Oka declarations. The only allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. See the [ANNS release checks](VERIFICATION.md) for the original v0.55.0 results.
