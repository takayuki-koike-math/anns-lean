module

public import ANNS.ChapterI.GreeneOpenCells
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.EMetricSpace.Paracompact

/-! # Metrizability of locally finite triangulations for I.7.37
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open SimplicialStars TopologicalSpace

variable {ι X : Type*} [TopologicalSpace X]

/-- The coordinates of a locally finite realization also give an embedding
for the uniform norm, without a countability hypothesis on the vertices. -/
theorem metric_realization (K : PreAbstractSimplicialComplex ι)
    (h : LocallyFinite (closedFaceIn K)) : MetrizableSpace (realization K) := by
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let e : realization K → BoundedContinuousFunction ι ℝ := fun x ↦
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete x.val 1 (by
      intro i
      obtain ⟨s,_,hs⟩ := x.property
      rw [Real.norm_eq_abs,abs_of_nonneg (hs.1 i)]
      exact GreeneWu.Stars.le_one hs i)
  let b (i : ι) : BoundedContinuousFunction ι ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun j ↦ if i = j then 1 else 0)
      1 (by intro j;split <;> simp)
  have hcov : ⋃ s,closedFaceIn K s = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨s,hs,hx⟩ := x.property
    exact mem_iUnion.mpr ⟨⟨s,hs⟩,hx⟩
  have hc : Continuous e := by
    apply h.continuous hcov (fun i ↦ (GreeneWu.Stars.compact_face i).isClosed)
    intro s
    have hsum : Continuous (fun x : realization K ↦ ∑ i ∈ s.val,x.val i • b i) := by
      exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_subtypeVal).smul continuous_const
    apply hsum.continuousOn.congr
    intro x hx
    apply DFunLike.ext
    intro i
    change x.val i = (∑ j ∈ s.val,x.val j • b j) i
    rw [_root_.sum_apply]
    change x.val i = ∑ j ∈ s.val,x.val j * (if j = i then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split
    · rfl
    · exact hx.2.1 _ (by assumption)
  have he : IsEmbedding e :=
    ⟨IsInducing.of_comp hc BoundedContinuousFunction.continuous_coe
      IsEmbedding.subtypeVal.isInducing,fun _ _ hxy ↦ Subtype.ext (congrArg (fun f : BoundedContinuousFunction ι ℝ ↦ (f : ι → ℝ)) hxy)⟩
  exact he.metrizableSpace

theorem metric_of_triangulation (T : Triangulation X ι) : MetrizableSpace X :=
  let : MetrizableSpace (realization T.complex) := metric_realization T.complex T.locallyFinite
  T.homeomorph.isEmbedding.metrizableSpace

end ANNS.LineClass
