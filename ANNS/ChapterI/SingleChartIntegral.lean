module

public import ANNS.ChapterI.OrientedAtlasIntegration

/-! # Localization of the global integral to one chart

If the compact support is contained in one chart, the global integral is
the ordinary unweighted coordinate integral. A subordinate smooth partition
is constructed, and its weights are removed using their sum on the support.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.OrientedAtlasIntegral

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (c : A → OpenPartialHomeomorph M E)
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (C : OrientedCover c)

theorem integral_eq_chart (K : Compacts M) (f : A → E → ℂ)
    (hf : ∀ i,LocallyIntegrableOn (f i) (c i).target μ)
    (hfK : Supported c K f) (hfc : Compatible c f) (j : A)
    (hKj : (K : Set M) ⊆ (c j).source) :
    integral c μ C K f=∫ y in (c j).target,f j y ∂μ := by
  classical
  obtain ⟨P⟩ := CompactSmoothPartition.exists_of_isCompact (E := E)
    (U := fun _ : A ↦ (c j).source) K.isCompact (fun _ ↦ (c j).open_source)
    (fun x hx ↦ mem_iUnion.mpr ⟨j,hKj hx⟩)
  let Q : CompactSmoothPartition (E := E) (fun i ↦ (c i).source) (K : Set M) := {
    Index := P.Index
    finite := P.finite
    chart := fun _ ↦ j
    weight := P.weight
    compact := P.compact
    subordinate := P.subordinate
    sum_eq_one := P.sum_eq_one }
  rw [integral_eq_partition c μ C K f hf hfK hfc Q Subset.rfl]
  change (∑ i : P.Index,∫ y in (c j).target,P.weight i ((c j).symm y) • f j y ∂μ)=_
  rw [← integral_finsetSum _ (fun i _ ↦ chart_weight_integrable μ (c j) (f j) (hf j)
    (P.weight i) (P.weight i).property.continuous (P.compact i) (P.subordinate i))]
  apply setIntegral_congr_fun (c j).open_target.measurableSet
  intro y hy
  dsimp only
  rw [← Finset.sum_smul]
  by_cases hx : (c j).symm y ∈ K
  · rw [P.sum_eq_one _ hx,one_smul]
  · rw [hfK j y hy hx,smul_zero]

end ANNS.OrientedAtlasIntegral
