module

public import ANNS.ChapterI.GraphCoreProjection

/-! # I.8.63. Distributional Laplacian and the energy identity by graph projection. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.GraphCore

open Filter Topology WithLp
open scoped InnerProductSpace ComplexConjugate
variable {V W H K : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
namespace Pair
variable (P : Pair V W H K)

def WeakLaplace (u v : H) : Prop :=
  ∀ x,⟪P.j (P.b (P.a x)),u⟫_ℂ=⟪P.j x,v⟫_ℂ

variable [CompleteSpace H] [CompleteSpace K]

/-- A distributional Laplacian in L² puts the vector in the first-order graph.
No assumption on the individual second compositions is needed. -/
theorem energy (h : NoDefect P.j (fun x ↦ P.b (P.a x)))
    {u v : H} (hu : P.WeakLaplace u v) :
    ∃ a : K,P.Weak u a ∧ ⟪u,v⟫_ℂ=(‖a‖:ℂ)^2 := by
  let : CompleteSpace P.minimal := P.testGraph.range.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨w,hm,z,hz,he⟩ := P.minimal.exists_add_mem_mem_orthogonal (toLp 2 (u+v,(0 : K)))
  have ho (t : WithLp 2 (H × K)) (ht : t ∈ P.minimal) :
      ⟪t.ofLp.1,u+v⟫_ℂ=⟪t.ofLp.1,w.ofLp.1⟫_ℂ+⟪t.ofLp.2,w.ofLp.2⟫_ℂ := by
    have ha := (P.minimal.mem_orthogonal z).mp hz t ht
    have hb : ⟪t,toLp 2 (u+v,(0 : K))⟫_ℂ=⟪t,w⟫_ℂ := by rw [he,inner_add_right,ha,add_zero]
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply] at hb
    simpa using hb
  have heq : u=w.ofLp.1 := by
    apply sub_eq_zero.mp
    apply h
    intro x
    have ha := ho (P.testGraph x) (P.test_mem x)
    change ⟪P.j x,u+v⟫_ℂ=⟪P.j x,w.ofLp.1⟫_ℂ+⟪P.k (P.a x),w.ofLp.2⟫_ℂ at ha
    rw [inner_add_right,← hu,P.minimal_weak hm] at ha
    rw [inner_sub_right,inner_add_left,inner_add_left,ha,sub_self]
  have ht := P.minimal_weak hm
  have ha := ho w hm
  rw [← heq] at ha ht
  rw [inner_add_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at ha
  exact ⟨_,ht,add_left_cancel ha⟩
end Pair

end ANNS.GraphCore
