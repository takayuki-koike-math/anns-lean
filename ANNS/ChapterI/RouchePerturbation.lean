module

public import ANNS.ChapterI.PolynomialWinding

/-! # Exercise I.1(ii). No change in the increment under a Rouché perturbation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.RootContinuity.Rouche

open Filter Topology Complex Metric Polynomial
open scoped BigOperators
variable {n : ℕ}

variable {f g : ℝ → ℂ}
theorem HasTurns.mul {m : ℕ} (h : HasTurns f n) (h' : HasTurns g m) :
    HasTurns (fun t ↦ f t*g t) (n+m) := by
  obtain ⟨u,hu,hu',he⟩ := h
  obtain ⟨v,hv,hv',he'⟩ := h'
  refine ⟨u+v,hu.add hv,by simp [hu',hv'],?_⟩
  intro t
  dsimp only
  rw [← he,← he',← exp_add]
  congr 1
  simp only [Pi.add_apply,Nat.cast_add]
  ring

theorem constant_turns {c : ℂ} (hc : c ≠ 0) : HasTurns (fun _ ↦ c) 0 :=
  ⟨fun _ ↦ log c,continuous_const,rfl,fun _ ↦ by simp [exp_log hc]⟩

theorem phase_turns : HasTurns phase 1 :=
  ⟨fun _ ↦ 0,continuous_const,rfl,fun _ ↦ by simp [phase]⟩

theorem phase_period : phase 1=phase 0 := by
  simp [phase,turn,period,exp_two_pi_mul_I]

theorem small_turns (hf : Continuous f) (h0 : f 1=f 0) (h : ∀ t,‖f t-1‖ < 1) :
    HasTurns f 0 := by
  have hs (t : ℝ) : f t ∈ slitPlane :=
    ball_one_subset_slitPlane (mem_ball_iff_norm.mpr (h t))
  refine ⟨fun t ↦ log (f t),hf.clog hs,by simp [h0],?_⟩
  intro t
  simpa using exp_log (slitPlane_ne_zero (hs t))

theorem HasTurns.perturb (h : HasTurns f n) (hf : Continuous f) (hg : Continuous g)
    (hf' : f 1=f 0) (hg' : g 1=g 0) (hsmall : ∀ t,‖g t-f t‖ < ‖f t‖) :
    HasTurns g n := by
  have hn (t : ℝ) : f t ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hsmall t))
  have hr : HasTurns (fun t ↦ g t / f t) 0 := by
    apply small_turns (hg.div hf hn) (by simp [hf',hg'])
    intro t
    rw [Pi.div_apply,div_sub_one (hn t),norm_div,div_lt_one (norm_pos_iff.mpr (hn t))]
    exact hsmall t
  simpa only [Nat.add_zero,mul_div_cancel₀ _ (hn _)] using h.mul hr

end ANNS.RootContinuity.Rouche
