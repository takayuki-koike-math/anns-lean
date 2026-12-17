# Chapter III · Complex analysis on domains in complex Euclidean spaces

[日本語](CHAPTER_III.ja.md) · [Numbered lookup](CHAPTER_III_LOOKUP.en.md) · [All chapters](../README.md)

Use the [numbered index](CHAPTER_III_LOOKUP.en.md) for **III.1.1–45** in [ANNS v1.2](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=351). It links 45 entries to 630 distinct declarations. The [supplement](CHAPTER_III_SUPPLEMENT.md) lists another 224 declarations for formulas (120)–(128) and five passages identified by their first printed page.

| ANNS | What to try | Example |
| --- | --- | --- |
| III.1.1–10, 25 | Bidegrees, positivity, normal coordinates and volume | [Positive forms](../Examples/PositiveForms.lean) |
| III.1.5–6 | The measure formulation and the cases p = 1 and p = n | [Positive currents](../Examples/EndpointCurrents.lean) |
| III.1.11–17 | The complex Hessian, a defining function and its Levi form | [Levi forms](../Examples/LeviForms.lean) |
| III.1.18–23 | Hartogs’ theorem, weak solutions and power series | [Separate holomorphy](../Examples/SeparateAnalyticity.lean) |
| (120)–(124), pp. 363–373 | Cauchy estimates, Montel’s theorem, local flows and inverse maps | [Several variables](../Examples/SeveralVariables.lean) |
| (125)–(128) | Pullbacks and coordinate invariance | [Coordinates](../Examples/CoordinateInvariance.lean) |
| III.1.24, 27, 28 | Boundary norms, completion, estimates on a cylinder | [Selected variables](../Examples/SelectedVariables.lean) |
| III.1.26, 28–34 | Weierstrass division and preparation, Noetherianity and factorization | [Local algebra](../Examples/LocalAlgebra.lean) |
| III.1.35–41 | Relations, common generators near a point, Oka’s first coherence theorem | [First coherence](../Examples/FirstCoherence.lean) |
| III.1.38–45 | Vanishing ideals, matrices, bounded-degree relations and stabilization | [Coherent sheaves](../Examples/CoherentSheaves.lean) |

Run `lake exe cache get` in the project root once. Choose a pair of commands to try one part of the library.

| Topic | Build | Check the example |
| --- | --- | --- |
| III.1.1–10, 25 | `lake build ANNS.ChapterIII.PositiveForms` | `lake env lean Examples/PositiveForms.lean` |
| III.1.5–6 | `lake build ANNS.ChapterIII.EndpointCurrents` | `lake env lean Examples/EndpointCurrents.lean` |
| III.1.11–17 | `lake build ANNS.ChapterIII.LeviForms` | `lake env lean Examples/LeviForms.lean` |
| III.1.18–23 | `lake build ANNS.ChapterIII.SeparateAnalyticity` | `lake env lean Examples/SeparateAnalyticity.lean` |
| (120)–(124) | `lake build ANNS.ChapterIII.SeveralVariables` | `lake env lean Examples/SeveralVariables.lean` |
| (125)–(128) | `lake build ANNS.ChapterIII.CoordinateInvariance` | `lake env lean Examples/CoordinateInvariance.lean` |
| III.1.41 | `lake build ANNS.ChapterIII.OkaFirst` | `lake env lean Examples/FirstCoherence.lean` |
| III.1.28–34 | `lake build ANNS.ChapterIII.LocalAlgebra` | `lake env lean Examples/LocalAlgebra.lean` |
| III.1.24, 27 | `lake build ANNS.ChapterIII.SelectedVariables` | `lake env lean Examples/SelectedVariables.lean` |

## Start with the theorem you need

The commands below print Lean imports and checks. They run before the library is built. Use `--all` for all declarations at a number or `--match` for one aspect.

```sh
python3 scripts/lookup.py III.1.18 --lean --limit 2
python3 scripts/lookup.py III.1.19 --lean --match weak_iff_analytic_representative
python3 scripts/lookup.py 'III.1.(120)' --lean --limit 1
python3 scripts/lookup.py III.1.P365 --lean --match compactAlgebra_complete
python3 scripts/lookup.py III.1.28 --lean --match theorem_1_28
python3 scripts/lookup.py III.1.28 --lean --match division_on_cylinder
python3 scripts/lookup.py III.1.41 --lean --all
```

After building, use a single import for the entry of interest. For example, the following checks division and preparation together.

```lean
import ANNS.ChapterIII.LocalAlgebra

#check ANNS.ChapterIII.Weierstrass.theorem_1_28
#check ANNS.ChapterIII.Weierstrass.theorem_1_29
#check ANNS.ChapterIII.theorem_1_33
```

### What does a weak solution give?

For an open set in ℂⁿ, [III.1.18](../ANNS/ChapterIII/HartogsWeak.lean) gives the series expansion, smoothness and the classical equations from separate holomorphy. [The weak condition](../ANNS/ChapterIII/WeakDbarTest.lean) includes local square integrability. III.1.19 gives a holomorphic function equal to the weak solution almost everywhere. Two such holomorphic representatives agree everywhere on the open set. The continuous case of III.1.18 applies to the original function.

```lean
import ANNS.ChapterIII.HartogsWeak

#check ANNS.ChapterIII.theorem_1_18
#check ANNS.ChapterIII.remark_1_19
#check ANNS.ChapterIII.theorem_1_18_continuous
#check ANNS.ChapterIII.Hartogs.Separate.analytic
```

III.1.20 and III.1.22 share the last declaration. The proof derives local boundedness and uses one-variable subharmonic estimates. For III.1.41, the [relations for separate holomorphy and weak data](../ANNS/ChapterIII/HartogsRelations.lean) use this comparison before applying the coherence theorem.

### Which positivity and which coordinates?

III.1.5 records a definition and compares smooth coefficients with their associated currents. III.1.6 compares weak and strong semipositivity at p = 1 and p = n. The measure used for current densities may be singular with respect to volume. These endpoint results leave the intermediate bidegrees open here.

In III.1.12–13 a reversal of the sign of a defining function swaps the positive and negative indices. In III.1.14 the order of the remainder depends on the C² or C³ hypothesis. III.1.25 gives holomorphic normal coordinates and the relation between the Riemannian volume and the top wedge power.

### Which division result?

- For a germ regular of order N in the last variable, [III.1.28](../ANNS/ChapterIII/WeierstrassDivision.lean) gives a quotient and a unique remainder with N coefficients. It allows N = 0. The proof applies preparation and the Oka division theorem for a distinguished polynomial.
- On a **fixed cylinder**, [division_on_cylinder](../ANNS/ChapterIII/HardyCylinder.lean) takes a normalized divisor and an explicit bound on its perturbation, with a contraction constant below one. It gives a norm bound on the quotient in the completion. The proof uses I.3.8 and the estimates (118)–(119). These hypotheses belong to this estimate.
- For III.1.29, the form of the preparation theorem in Oka gives the polynomial factor. Its degree and uniqueness are identified in ANNS. This changes the order of the proof in the notes. The [dependency test](../Verification/LocalAlgebraAudit.lean) guards against circularity.

### How does Oka’s theorem enter?

III.1.36 formulates local generation by one finite tuple spanning the stalks throughout a neighborhood. The Oka formulation uses finite type and kernels of maps from finite free sheaves. [The comparison](../ANNS/ChapterIII/CoherentDefinition.lean) proves both directions. The stalk calculations use II.3.58.

The [proof of III.1.41](../ANNS/ChapterIII/OkaFirst.lean) applies [Oka.AnalyticSheaf.oka_first](../Oka/FirstCoherence.lean) via that comparison on any open subset of ℂⁿ. The [proof-dependency test](../Verification/FirstCoherenceAudit.lean) requires the Oka theorem in III.1.41 and excludes it from the definition comparison. The case n = 0 is included. For III.1.37 the formalization covers the mathematical statements around (135), including local lifts and finite generation of the stalks.

For III.1.44–45 the [stabilization proof](../ANNS/ChapterIII/StrongNoetherian.lean) uses Oka’s result for directed families. The index and the neighborhood work for the whole compact set. For an arbitrary family of global sections, a finite subfamily suffices on each relatively compact open set.

## Sources and checks

The repository contains the required part of Oka 0.64.0 under [Oka](../Oka), with a separate Lean namespace and no dependency on ANNS. The [source record](CHAPTER_III_SOURCES.json) lists the direct imports, all 900 source hashes and the basis for each entry. Related background results inside Oka do not count as formalizations of ANNS §2. See [attribution](THIRD_PARTY_NOTICES.md), [assumptions](ASSUMPTIONS.md) and [verification](VERIFICATION.md).
