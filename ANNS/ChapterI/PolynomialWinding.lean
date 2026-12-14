module

public import ANNS.ChapterI.RootContinuity
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Exercise I.1(ii). Uniqueness of the exponential increment. -/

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

/-- A continuous logarithm on the parameter interval need not close up.
Its increment, however, is independent of the lift. -/
theorem constant_logarithm {f : ℝ → ℂ} (hf : Continuous f) (he : ∀ t,exp (f t)=1) :
    ∀ s t,f s=f t := by
  have h : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have hc : Continuous (fun s ↦ (f s-f t).im) := continuous_im.comp (hf.sub continuous_const)
    have h0 : (f t-f t).im ∈ Ioo (-Real.pi) Real.pi := by
      simp [Real.pi_pos]
    filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h0)] with s hs
    have h1 : exp (f s-f t)=1 := by rw [exp_sub,he,he,div_one]
    apply sub_eq_zero.mp
    rw [← log_exp hs.1 hs.2.le,h1,Complex.log_one]
  exact h.apply_eq_of_preconnectedSpace

def period : ℂ := 2*(Real.pi:ℂ)*I
def turn (t : ℝ) := (t:ℂ)*period
def phase (t : ℝ) := exp (turn t)

theorem phase_continuous : Continuous phase := by unfold phase turn; fun_prop
theorem phase_norm (t : ℝ) : ‖phase t‖=1 := by
  rw [phase,turn,period,← mul_assoc]
  simpa using norm_exp_ofReal_mul_I (t*(2*Real.pi))

def HasTurns (f : ℝ → ℂ) (n : ℕ) : Prop :=
  ∃ g : ℝ → ℂ,Continuous g ∧ g 1=g 0 ∧ ∀ t,exp (n*turn t+g t)=f t

theorem HasTurns.unique {m : ℕ} {f : ℝ → ℂ} (h : HasTurns f n) (h' : HasTurns f m) :
    n=m := by
  obtain ⟨g,hg,hg',hg''⟩ := h
  obtain ⟨k,hk,hk',hk''⟩ := h'
  let H (t : ℝ) := (n*turn t+g t)-(m*turn t+k t)
  have hc : Continuous H := by unfold H turn; fun_prop
  have he (t : ℝ) : exp (H t)=1 := by
    unfold H
    rw [exp_sub,hg'',hk'',div_self]
    rw [← hg'']
    exact exp_ne_zero _
  have ha := constant_logarithm hc he 1 0
  simp only [H,turn,ofReal_one,ofReal_zero,zero_mul,one_mul,hg',hk'] at ha
  have hz : period ≠ 0 := by
    unfold period
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hnm : (n:ℂ)*period=m*period := by linear_combination ha
  exact_mod_cast mul_right_cancel₀ hz hnm

end ANNS.RootContinuity.Rouche
