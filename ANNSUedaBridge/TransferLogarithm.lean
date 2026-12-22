module

public import ANNSUedaBridge.TransferBranch
public import Mathlib.Analysis.Complex.BranchLogRoot

/-! # ANNS III.3.12. Holomorphic branches of logarithms on disks. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Transfer
variable {X : Type*} [TopologicalSpace X] {U : Set X}
variable {r R δ : ℝ} {a b c z w : ℂ} {g : ℂ → ℂ} {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}


/-- A logarithm on the parameter disk. Upgrade mathlib's continuous lift
by identifying it locally with a holomorphic inverse to exp. -/
theorem holomorphic_log (hg : DifferentiableOn ℂ g (ball 0 r)) (hr : 0 < r)
    (hne : ∀ t ∈ ball 0 r, g t ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 r) ∧
      ∀ t ∈ ball 0 r, (L t).re = Real.log ‖g t‖ ∧ Complex.exp (L t) = g t := by
  let _ : ContractibleSpace (ball (0 : ℂ) r) :=
    (convex_ball (0 : ℂ) r).contractibleSpace ⟨0,mem_ball_self hr⟩
  have hsc : IsSimplyConnected (ball (0 : ℂ) r) := by
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨L,hL,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hg.continuousOn (by rintro ⟨x,hx,h⟩; exact hne x hx h)
  change ∀ ⦃x⦄, x ∈ ball 0 r → Complex.exp (L x) = g x at he
  refine ⟨L,?_,fun t ht => ⟨?_,he ht⟩⟩
  · intro t ht
    have hd := Complex.hasStrictDerivAt_exp (L t)
    have hi := (hd.to_localInverse (Complex.exp_ne_zero _)).hasDerivAt.differentiableAt
    conv at hi => arg 3; rw [he ht]
    refine ((hi.comp t (hg.differentiableAt (isOpen_ball.mem_nhds ht))).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds ht,(hL.continuousAt (isOpen_ball.mem_nhds ht)).eventually
      (hd.eventually_left_inverse (Complex.exp_ne_zero _))] with t' ht' h
    rw [comp_apply,← he ht']
    exact h.symm
  · rw [← he ht,Complex.norm_exp,Real.log_exp]

end Transfer
end
end ANNS.ChapterIII.Dynamics
