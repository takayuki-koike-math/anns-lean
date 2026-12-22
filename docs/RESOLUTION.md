# III.2.72 · Resolution towers and local factorizations

[日本語](RESOLUTION.ja.md) · [Chapter III](CHAPTER_III.md) · [Assumptions](ASSUMPTIONS.md) · [ANNS v1.2, p. 442](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=460)

**For any reduced complex space**, use [`theorem_2_72_ordered`](../ANNS/ChapterIII/SyncOrderedResolutionTheorem.lean). The only hypotheses are `IsComplexSpace R` and `Reduced R`. It constructs a proper modification $π:T\to R$ from a complex manifold, isomorphic over the regular locus. The reduced inverse image of the singular locus has simple normal crossings and may be empty. No global embedding is required.

## One resolution on the whole space

```lean
import ANNS.ChapterIII.SyncOrderedResolutionTheorem
import ANNS.ChapterIII.SyncExactChanges
import ANNS.ChapterIII.SyncChangedSingular

open CategoryTheory ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

example {R : LocRingSpC} (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Nonempty (ResolvedFamily π) :=
  ResolvedFamily.exists_family h hr

#check theorem_2_72_ordered
#check finite_ordered_of_compact_singular
#check OrderedBlowups.exact_changes
#check ResolvedFamily.change_loci
#print axioms theorem_2_72_ordered
```

The blowups have smooth closed centers over the singular locus. Rational labels put them in one order on the whole space. For any relatively compact open subset $U$ of $R$, restrict **the same map** to the full inverse image of $U$. Only finitely many stages act nontrivially there. The finite factorization uses the restricted global blowups in their original order. This is the local finiteness specified on p. 442.

| What you need | Declaration |
| --- | --- |
| The map and its ordered blowups packaged together | [`ResolvedFamily.exists_family`](../ANNS/ChapterIII/SyncResolvedFamily.lean) |
| The list of all stages whose centers meet the inverse image of $U$ | `theorem_2_72_ordered` |
| A factorization retaining only stages that are non-isomorphisms over $U$ | [`OrderedBlowups.exact_changes`](../ANNS/ChapterIII/SyncExactChanges.lean) |
| The closed loci of change form a locally finite family with union equal to the singular locus | [`ResolvedFamily.change_loci`](../ANNS/ChapterIII/SyncChangedSingular.lean) |
| A finite factorization of the entire map when the singular locus is compact | `finite_ordered_of_compact_singular` |

The two lists of stages can differ. For example, blowing up a Cartier divisor can be an isomorphism even though the center is nonempty.

**Multiplicity over a point.** For a fixed ordered resolution, [`ResolvedFamily.maxMultiplicity`](../ANNS/ChapterIII/SyncSingularMultiplicity.lean) takes the maximum over the fiber of the multiplicities of the pulled-back singular ideal along the local normal crossing components. The maximum is attained and is zero exactly off the singular locus. It is upper semicontinuous. For each natural number m the set where the maximum exceeds m is analytic. [`ResolvedFamily.max_in_charts`](../ANNS/ChapterIII/SyncMultiplicityTest.lean) tests an upper bound in adapted coordinates. Import `ANNS.ChapterIII.ResolutionMultiplicity` for these results.

**If you used v0.73.0 or earlier**, check whether your proof takes `Resolution.DesingularizationInput` as an argument. Version 0.74.0 proved its negation. A lemma taking this argument remains a valid implication in Lean, but its premise is impossible. Such a lemma cannot establish the claimed application. Its list of axioms alone will not reveal the problem. Read the hypotheses with `#check`.

## When each connected component of the singular locus is compact

Let $R$ be a reduced complex space with singular locus $S$. If every connected component of $S$ is compact, [`resolve_compact_components`](../ANNS/ChapterIII/LocalBlowCompactComponents.lean) gives a **single tower** of blowups with smooth centers indexed by the natural numbers. The resulting modification is an isomorphism over the regular locus. Its source is smooth and the inverse image of $S$ has simple normal crossings.

The theorem needs no bound on the dimension of $R$ or on the lengths of the finite sequences used near individual components. The entire locus $S$ may be noncompact. Only finitely many stages act nontrivially over any relatively compact open set.

```lean
import ANNS.ChapterIII.LocalResolutionSeries
import ANNS.ChapterIII.LocalResolutionDifference

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check IdentityGluing.Neighbourhoods.resolve_compact_components
#check IdentityGluing.Neighbourhoods.desingularize_compact_components
#check LocalBlowups.tower_iff_compact_components
#check LocalBlowups.strict_difference
#check LocalBlowups.two_not_one
#check LocalBlowups.essential_limit
#check LocalBlowups.crossings_dimension
```

Fix a proper modification $\pi$ satisfying `Over π W`, which includes being an isomorphism off $W$. If each connected component of $W$ is compact, [`tower_iff_compact_components`](../Examples/LocalResolutionDifference.lean) compares two descriptions of the same map. A single such tower exists exactly when the map factors into finitely many blowups over each relatively compact open subset. The factorization may depend on the open set.

## When two towers are needed

The [counterexample to the old input](../Examples/NaturalTowerCounterexample.lean) has a connected noncompact singular locus. [`strict_difference`](../ANNS/ChapterIII/LocalBlowDifference.lean) gives a proper modification with smooth source and local finite factorizations, although no single tower of the required type can have smooth source. [`two_not_one` and `essential_limit`](../ANNS/ChapterIII/LocalBlowLimit.lean) show how to obtain such a modification using two towers in succession. The second starts at the limit of the first. In this example the first cannot be replaced by a finite sequence.

More generally, let $W$ be an analytic subset of $S$ with compact connected components. Suppose each point of $S$ outside $W$ has a normal crossings presentation and local dimension at most $n$. Then [`crossings_dimension`](../ANNS/ChapterIII/LocalBlowBounded.lean) gives a smooth source using $n+1$ successive towers. The [examples](../Examples/LocalResolutionSeries.lean) include local finiteness and the isomorphism over the regular locus. The successive-tower results make no claim of simple normal crossings for the full inverse image.

## Finite resolution near any compact set

Let `u : IsComplexSpace R`, `v : Reduced R` and `k : IsCompact K`. The space and its singular locus may both be noncompact. [`Marked.CompactPart.finite_near u v k`](../ANNS/ChapterIII/SamuelNearFinite.lean) gives a single open neighborhood of the whole of $K$ with a finite resolution. It also gives a log resolution that principalizes the ideal of the singular locus. The inverse image of the singular locus has simple normal crossings.

```lean
import ANNS.ChapterIII.CompactPartResolution
import ANNS.ChapterIII.LocalResolutionFactors
import ANNS.ChapterIII.LocalResolutionSNC

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check Marked.CompactPart.finite_near
#check Marked.CompactPart.finite_window
#check Marked.CompactPart.uniform_log
#check LocalBlowups.factored_any_iff
#check LocalBlowups.Compatible.finite_smoothing
#check LocalBlowups.Compatible.log_singular
#check LocalBlowups.LogModification.formula
```

- Use `finite_window` for a specified open subset with compact closure. [`log_open`](../ANNS/ChapterIII/SamuelNearEnlarge.lean) requires only that the image of its singular locus have compact closure in $R$.
- [`uniform_log`](../ANNS/ChapterIII/SamuelNearUniform.lean) chooses one log resolution on an open set containing $K$ and the entire regular locus. For open immersions into $R$ whose singular locus maps into this fixed $K$, pullbacks of the chosen resolution have a common bound on the number of blowups. See the [examples](../Examples/CompactPartResolution.lean).

## When can the local maps be glued?

For one proper modification $π$, [`LocalBlowups.OnOpens`](../ANNS/ChapterIII/LocalBlowOpens.lean) asks for a finite factorization of its restriction over every relatively compact open subset. The number and order of the blowups may depend on the subset. [`factored_any_iff`](../ANNS/ChapterIII/LocalBlowAny.lean) identifies this condition with the formulation using bounds on compact subsets.

For [`Compatible.log_singular`](../ANNS/ChapterIII/LocalBlowGlobal.lean) give a nonempty family of local modifications of a reduced complex space satisfying all three conditions.

1. Their open regions cover $R$.
2. For each pair there is a third region containing both. The final map over that region restricts to the two given final maps. [`Chart.Included`](../ANNS/ChapterIII/LocalBlowIncluded.lean) identifies each smaller source with the full inverse image of its region by an open immersion over $R$.
3. Each local map is a log resolution of the ideal of the singular locus on its region.

The result is one global proper modification with these restrictions, smooth source and simple normal crossings inverse image of the singular locus. [`LogModification.formula`](../ANNS/ChapterIII/LocalBlowLog.lean) gives the unique effective Cartier divisor in (168). With only finite factorizations and smooth sources, [`Compatible.finite_smoothing`](../Examples/LocalResolutionFactors.lean) gives a smoothing. See the [examples with simple normal crossings](../Examples/LocalResolutionSNC.lean).

**How this relates to the general theorem.** Choosing resolutions independently near different compact sets need not produce compatible maps. The uniform bound for one $K$ does not supply this compatibility as $K$ varies. `theorem_2_72_ordered` constructs a common order and compatible restrictions without asking the caller for a family of maps.

## When the singular locus is compact

```lean
import ANNS.ChapterIII.SamuelCompactResolution
import ANNS.ChapterIII.NaturalTowerCounterexample

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check Marked.Samuel.compact_singular_resolution
#check Marked.Samuel.compact_resolution
#check Marked.Samuel.compact_input
#check Marked.Samuel.separated_pieces
#check NaturalTower.Sheets.counterexample
#check NaturalTower.Sheets.not_desingularizationInput
```

Let `u : IsComplexSpace R`, `v : Reduced R` and `c : IsCompact (singular R)`. The space may be noncompact and the singularities need not be isolated. No global embedding, bound on embedding dimension or special local model is required.

Use [`Marked.Samuel.compact_singular_resolution u v c`](../ANNS/ChapterIII/SamuelSaturateResolution.lean). Its conclusion [`Monomial.Separation.FiniteResolution R`](../ANNS/ChapterIII/SeparationResolution.lean) gives a proper modification from a complex manifold by finitely many blowups with smooth closed centers over the singular locus. It is an isomorphism over the regular locus. The inverse image of the singular locus has simple normal crossings.

| Data available | What to use |
| --- | --- |
| The entire space is compact | `Marked.Samuel.compact_resolution u v` with `[CompactSpace R.space]` |
| You need a tower for this particular space | [`Marked.Samuel.compact_input u v c`](../ANNS/ChapterIII/SamuelComponentTest.lean) gives a smooth source, a map and existence of its tower. The universal argument `DesingularizationInput` cannot be supplied by this result. |
| A countable open partition, each piece with compact singular locus | [`Marked.Samuel.separated_pieces`](../ANNS/ChapterIII/SamuelComponentPieces.lean) gives `Parallel.Resolved R`. The number of steps can vary with the piece. |
| A sequence stabilizing with simple normal crossings near each compact subset of the singular locus | Use the [finite-stage criterion](STATIONARY.md) with the given sequence. |

See the [examples for compact singular loci](../Examples/SamuelCompactResolution.lean) and [other sufficient conditions](CHAPTER_III.md#principalization-and-resolution).

[Full declaration names for the earlier implications and their replacements](NATURAL_TOWER_COUNTEREXAMPLE.ja.md)

## What failed in the old input?

The [old input](../ANNS/ChapterIII/DesingularizationInput.lean) quantified over **every** reduced complex space. It required one global sequence of stages indexed by the natural numbers for each space. The notes ask for a locally finite construction, with only finitely many nontrivial steps over each relatively compact open set. The wording on p. 442 does not explicitly impose a single global order of type ω.

The [counterexample](../ANNS/ChapterIII/NaturalCounterexample.lean) uses the reduced union in ℂ³ of the two graphs

$$
z=0, \qquad z=y^2-x\varphi(x)^2 .
$$

The entire function $\varphi$ has order $n$ at each nonnegative integer $n$. The growing orders of contact give an obstruction to resolving this space by a tower of the specified form. [`NaturalTower.Sheets.counterexample`](../Examples/NaturalTowerCounterexample.lean) rules out such a tower with smooth source. The [two-tower construction](../Examples/LocalResolutionSeries.lean) supplies a smooth source for this same surface. The same surface also satisfies `theorem_2_72_ordered`, which allows the order of the labels to differ from the order of the natural numbers.

## Migrating earlier applications

For III.2.72, replace `remark_2_72` with `theorem_2_72_ordered`. For `finite_desingularization` with compact singular locus, use `finite_ordered_of_compact_singular`. The return types differ, so extract the relevant conclusion instead of trying to instantiate `DesingularizationInput`. The [direct proofs via integration on the regular locus](CHAPTER_III.md#integration-current) also avoid this input. The following names are useful starting points in the finder.

| ANNS | Declaration |
| --- | --- |
| III.2.96 | `theorem_2_96_direct` |
| III.2.98 | `remark_2_98_hom_direct` |
| III.2.99 | `theorem_2_99_direct` |
| III.2.103 | `theorem_2_103_direct` |
| III.2.139 | `lemma_2_139_direct` |
| III.2.142 | `Intersection.formula_198` |
| III.2.144 | `Intersection.divisorPair_symm` |

[Principalization of coherent ideals on manifolds](ASSUMPTIONS.md#local-principalization) in III.2.71 remains available in any dimension under the hypotheses in the notes.
