module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville

/-! # ANNS I.9.3 — one-sided Liouville for harmonic functions on the plane
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace
variable {h : ℂ → ℝ}

/-- The harmonic-conjugate argument of Appendix p.854, with an exponential
mapping the right half plane into the disc. An arbitrary lower bound suffices. -/
theorem harmonic_lower_bound (hh : HarmonicOnNhd h univ) {b : ℝ}
    (hb : ∀ z,b ≤ h z) (z w : ℂ) : h z = h w := by
  obtain ⟨F,hF,rfl⟩ := hh.exists_analyticOnNhd_univ_re_eq
  have hf : Differentiable ℂ F := fun x ↦ (hF x (mem_univ x)).differentiableAt
  have hd : Differentiable ℂ (fun x ↦ Complex.exp (-F x)) := hf.neg.cexp
  have hbound : Bornology.IsBounded (range (fun x ↦ Complex.exp (-F x))) := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := Real.exp (-b))).subset ?_
    rintro _ ⟨x,rfl⟩
    rw [mem_closedBall,dist_zero_right,Complex.norm_exp,Complex.neg_re,Real.exp_le_exp]
    exact neg_le_neg (hb x)
  have e := congrArg norm (hd.apply_eq_apply_of_bounded hbound z w)
  simpa only [Complex.norm_exp,Complex.neg_re,Real.exp_eq_exp,neg_inj] using e

theorem mini_exercise_9_3 (hh : HarmonicOnNhd h univ) (hp : ∀ z,0 < h z) :
    ∃ a : ℝ,0 < a ∧ ∀ z,h z = a :=
  ⟨h 0,hp 0,fun z ↦ harmonic_lower_bound hh (fun x ↦ (hp x).le) z 0⟩

end ANNS.OneVariable
