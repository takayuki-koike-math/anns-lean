module

public import ANNS.ChapterII.FaceNeighborhoodThreshold
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # ANNS II.3.117. The coordinate-product realization embeds in the space of bounded functions with the sup metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars OrderedCech.TopologicalComparison.Barycentric
open Set Topology Filter
open scoped Classical unitInterval
universe u v
variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} (Δ : Set (Finset ι))
    {x y : realization K} {s : Finset ι} {a b : ℝ}

theorem coordinate_le (x : realization K) (i : ι) : x.val i ≤ 1 := by
  obtain ⟨s,_,h⟩ := x.property
  by_cases hi : i ∈ s
  · exact (Finset.single_le_sum (f := x.val) (fun j _ ↦ h.1 j) hi).trans h.2.2.le
  · rw [h.2.1 i hi]
    exact zero_le_one

theorem uniform_bound {m : ℕ} (h : y ∈ cell x m) (i : ι) :
    dist (y.val i) (x.val i) ≤ 1 - scale m := by
  obtain ⟨l,r⟩ := coordinate_bounds h i
  rw [Real.dist_eq,abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr (scale_lt m).le)
      (sub_nonneg.mpr (coordinate_le x i))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (scale_lt m).le) (nonneg x i)]

/-- We use the subspace topology inherited from the product of coordinate lines. -/
theorem metrizable (K : PreAbstractSimplicialComplex ι) : MetrizableSpace (realization K) := by
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let f : realization K → BoundedContinuousFunction ι ℝ := fun x ↦
    BoundedContinuousFunction.mkOfBound ⟨x.val,continuous_of_discreteTopology⟩ 1 (by
      intro i j
      change dist (x.val i) (x.val j) ≤ 1
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [nonneg x i,nonneg x j,coordinate_le x i,coordinate_le x j])
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨m,hm⟩ := (scale_tendsto.eventually (Ioi_mem_nhds (sub_lt_self (1:ℝ) hε))).exists
    filter_upwards [(isOpen_cell x m).mem_nhds (mem_cell x m)] with y hy
    have hε' : 1 - ε < scale m := hm
    exact lt_of_le_of_lt ((BoundedContinuousFunction.dist_le
      (sub_nonneg.mpr (scale_lt m).le)).mpr (fun i ↦ uniform_bound hy i)) (by linarith)
  have he : IsEmbedding f := IsEmbedding.of_comp hf BoundedContinuousFunction.continuous_coe
    (IsEmbedding.subtypeVal (p := fun x ↦ x ∈ realization K))
  exact he.metrizableSpace

end ANNS.ChapterII.FaceNeighborhood
