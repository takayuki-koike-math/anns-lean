module

public import ANNS.ChapterI.EllipticGreen
public import ANNS.ChapterI.SelfAdjointDecomposition
public import ANNS.ChapterI.BanachPencil

/-! # I.8.34: a resolvent neighborhood on the kernel complement

The actual self-adjoint realization has range equal to its orthogonal kernel
complement. The inverse on that range, followed by a convergent Neumann
series, gives a two-sided bounded inverse of `P - z j` near zero. Generic
compactness and estimate hypotheses remain explicit.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Topology
open scoped InnerProductSpace

namespace ANNS.EllipticEstimate

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j P : V →L[ℂ] H) (hj : Injective j) (hc : IsCompactOperator j)
    {C : ℝ} (hC : 0 ≤ C) (hest : Estimate j P C)
    (hd : Dense ((realization j P).domain : Set H))
    (hs : (realization j P).adjoint=realization j P)

include hj hc hC hest hd hs in
theorem selfAdjoint_ambient_range : (ambientKernel j P)ᗮ=P.range := by
  have hr : IsClosed ((realization j P).toFun.range : Set H) := by
    rw [realization_range j P hj]
    exact range_closed j P hj hc hC hest
  have h := Operator.selfAdjoint_range_eq_orthogonal_kernel (realization j P) hd
    (realization_closed j P hj hC hest) hs hr
  rw [realization_range j P hj,realization_kernel j P hj] at h
  exact h.symm

def complementInclusion : complement j P →L[ℂ] P.range :=
  (j.comp (complement j P).subtypeL).codRestrict P.range (fun w ↦ by
    rw [← selfAdjoint_ambient_range j P hj hc hC hest hd hs]
    exact w.property)

theorem complementInclusion_apply (w : complement j P) :
    (complementInclusion j P hj hc hC hest hd hs w).val=j w.val := rfl

include hj hc hC hest hd hs in
theorem exists_reduced_resolvent :
    ∃ ε : ℝ,0 < ε ∧ ∀ z : ℂ,‖z‖ < ε → ∃ R : P.range →L[ℂ] complement j P,
      (∀ y : P.range,P (R y).val-z • j (R y).val=y.val) ∧
      (∀ w : complement j P,
        R ((complementRangeMap j P) w-z • complementInclusion j P hj hc hC hest hd hs w)=w) := by
  let : CompleteSpace (complement j P) := (complement_closed j P).completeSpace_coe
  obtain ⟨ε,hε,he⟩ := BanachPencil.exists_inverse (complementRangeEquiv j P hj hc hC hest)
    (complementInclusion j P hj hc hC hest hd hs)
  refine ⟨ε,hε,fun z hz ↦ ?_⟩
  obtain ⟨R,hR,hL⟩ := he z hz
  refine ⟨R,?_,hL⟩
  intro y
  exact congrArg Subtype.val (hR y)

end ANNS.EllipticEstimate
