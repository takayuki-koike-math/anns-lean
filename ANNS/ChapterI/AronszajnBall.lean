module

public import ANNS.ChapterI.AronszajnInequality

/-! # I.8.65. Exactly the local ball implication used in the general reduction. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.UniqueContinuation

open Filter Topology Metric
open scoped ContDiff
variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Module
/-- Local system form used at ANNS p.189 ([Ar] pp.235–236, Remark 3 p.248,
[Sa] §2 p.212). This is a premise of the general reduction, never an axiom. -/
def BallPrinciple (b : Basis ι ℝ E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Prop :=
  ∀ (a : E → ι → ι → ℝ) (f : E → F) (x : E) (r K : ℝ),0 < r → 0 < K →
    RegularPrincipal a (ball x r) → ContDiffOn ℝ ∞ f (ball x r) →
    (∀ y ∈ ball x r,‖principal b a f y‖ ≤ K*(‖f y‖+‖fderiv ℝ f y‖)) →
    ∀ z ∈ ball x r,f =ᶠ[𝓝 z] 0 → EqOn f 0 (ball x r)

theorem System.propagates (P : System ι E F) {U : Set E} (ho : IsOpen U) (h : P.Regular U)
    (hAr : BallPrinciple P.basis F) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    (he : ∀ y ∈ U,P.apply f y=0) : Propagates f U := by
  intro x hx
  obtain ⟨K,hk,hK⟩ := P.estimate_near ho h he hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) hK)
  have hs' : ball x r ⊆ U := fun _ hy ↦ (hs hy).1
  have ha : RegularPrincipal P.a (ball x r) :=
    ⟨fun i j ↦ (h.1.1 i j).mono hs',fun y hy ↦ h.1.2.1 y (hs' hy),
      fun y hy ↦ h.1.2.2 y (hs' hy)⟩
  exact ⟨r,hr,hs',hAr P.a f x r K hr hk ha (hf.mono hs') (fun _ hy ↦ (hs hy).2)⟩

end ANNS.UniqueContinuation
