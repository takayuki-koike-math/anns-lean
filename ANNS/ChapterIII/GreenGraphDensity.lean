module

public import ANNS.ChapterIII.AbstractGreenCutoffs
public import ANNS.ChapterIII.JointGraphBounds

/-! # ANNS III.2.107. Equality of the maximal and minimal graphs from Green duality -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory LineDeriv
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace ANNS.ChapterIII.Friedrichs
open L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : E → ℝ} {ε : ℝ}


open GraphCore WithLp

variable {V W Z H F G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {P : Pair V W H F} [CompleteSpace H] [CompleteSpace F]

theorem Green.member (h : Green P) {u v} (hv : P.Weak u v) :
    toLp 2 (u,v) ∈ P.minimal := by
  rw [GraphCore.Pair.minimal,← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro z hz
  have he : P.dual.Weak z.ofLp.2 (-z.ofLp.1) := by
    intro x
    have ht := (P.testGraph.range.mem_orthogonal z).mp hz (P.testGraph x) ⟨x,rfl⟩
    rw [WithLp.prod_inner_apply] at ht
    change ⟪P.j x,z.ofLp.1⟫_ℂ + ⟪P.k (P.a x),z.ofLp.2⟫_ℂ = 0 at ht
    change ⟪P.j x,-z.ofLp.1⟫_ℂ = ⟪P.k (P.a x),z.ofLp.2⟫_ℂ
    rw [inner_neg_right]
    exact (eq_neg_of_add_eq_zero_right ht).symm
  rw [WithLp.prod_inner_apply]
  change ⟪u,z.ofLp.1⟫_ℂ + ⟪v,z.ofLp.2⟫_ℂ = 0
  rw [h hv he,inner_neg_right,add_neg_cancel]

omit [CompleteSpace F] in
theorem Green.adjoint (h : Green P) (hj : DenseRange P.j) (hk : DenseRange P.k) :
    P.maximal.adjoint = P.dual.maximal := by
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (P.maximal_dense hj hk)]
  ext ⟨v,u⟩
  rw [Submodule.mem_adjoint_iff,P.dual.maximal_graph hj]
  constructor
  · intro ht x
    exact (sub_eq_zero.mp (ht _ _ (L2Existence.maximal_test P hk x))).symm
  · intro hw a b hb
    exact sub_eq_zero.mpr (h ((P.maximal_graph hk _ _).mp hb) hw)

variable [CompleteSpace G]

theorem green_joint (P : Pair V W H F) (Q : Pair W Z F G) (hj : P.k = Q.j)
    (h : Green (Q.joint P.dual hj)) : L2Existence.Joint P Q := by
  intro u v w hv hw
  let D := Q.joint P.dual hj
  have he : D.Weak u (toLp 2 (v,w)) := (Q.joint_weak P.dual hj).mpr ⟨hv,hw⟩
  obtain ⟨a,ha,hb⟩ := D.approximate (h.member he)
  have ht := ((prodContinuousLinearEquiv 2 ℂ G H).continuous.tendsto _).comp hb
  change Tendsto (fun i ↦ (Q.k (Q.a (a i)),P.j (P.b (a i)))) atTop (𝓝 (v,w)) at ht
  refine ⟨a,?_,ht.fst_nhds,ht.snd_nhds⟩
  rw [hj]
  exact ha

end ANNS.ChapterIII.Friedrichs
