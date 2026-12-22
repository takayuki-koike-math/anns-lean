module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import ANNS.ChapterIII.CircleTrace

/-! # Turning exterior preservation into positive angular speed -/

@[expose] public section

open Filter Function Topology Set Metric

namespace ANNS.ChapterIII.Dynamics.Collar

noncomputable section

variable {g : Circle ≃ₜ Circle} {G H : ℂ → ℂ}

private theorem project_deriv {f : ℝ → ℝ} {x c : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y : ℝ => (Circle.exp (c * f y) : ℂ))
      ((Circle.exp (c * f x) : ℂ) * ((c:ℂ) * deriv f x * Complex.I)) x := by
  simpa only [Circle.coe_exp,Complex.ofReal_mul] using
    ((hf.hasDerivAt.const_mul c).ofReal_comp.mul_const Complex.I).cexp

theorem lift_deriv (hG : Extends g G) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hl : ∀ t, proj (f t) = g (proj t)) (x : ℝ) :
    deriv G (proj x) * proj x / G (proj x) = ((deriv f x:ℝ):ℂ) := by
  let c := 2 * Real.pi
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by unfold c; positivity)
  let p : ℝ → ℂ := fun t => Circle.exp (c * t)
  have hp : HasDerivAt p (p x * ((c:ℂ)*Complex.I)) x := by
    simpa [p] using (project_deriv (f := id) (x := x) (c := c) differentiableAt_id)
  have hm : HasDerivAt G (deriv G (p x)) (p x) :=
    (hG.hol (proj x)).differentiableAt.hasDerivAt
  have heq : G ∘ p = (fun y => (Circle.exp (c * f y) : ℂ)) := by
    funext y
    change G (proj y) = (proj (f y) : ℂ)
    rw [hG.agrees,hl]
  have hm' := hm.comp x hp
  rw [heq] at hm'
  have hco := hm'.unique (project_deriv (c := c) (hf x))
  have he : (Circle.exp (c*f x) : ℂ) = G (proj x) := by
    change (proj (f x) : ℂ) = G (proj x)
    rw [hl,hG.agrees]
  rw [he,show p x = (proj x:ℂ) from rfl] at hco
  have hn : G (proj x) ≠ 0 := by rw [hG.agrees]; exact Circle.coe_ne_zero _
  rw [div_eq_iff hn]
  apply mul_right_cancel₀ (mul_ne_zero hc Complex.I_ne_zero)
  linear_combination hco

theorem Extends.noncritical (hG : Extends g G) (hH : Extends g.symm H) (z : Circle) :
    deriv G (z:ℂ) ≠ 0 := by
  have hh : DifferentiableAt ℂ H (G z) := by
    rw [hG.agrees]
    exact (hH.hol (g z)).differentiableAt
  have h := hh.hasDerivAt.comp (z:ℂ) (hG.hol z).differentiableAt.hasDerivAt
  have hi : HasDerivAt id (deriv H (G z) * deriv G (z:ℂ)) (z:ℂ) :=
    h.congr_of_eventuallyEq (EventuallyEq.symm (hG.inverse hH z))
  intro hzero
  have he := hi.unique (hasDerivAt_id (z:ℂ))
  simp [hzero] at he

theorem Extends.normal_nonneg (hG : Extends g G) (z : Circle)
    (hs : ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), 1 ≤ ‖G ((s:ℂ)*z)‖) :
    0 ≤ (deriv G (z:ℂ) * z / G z).re := by
  let u := fun w : ℂ => G (w*z)/G z
  have hn : G z ≠ 0 := by rw [hG.agrees]; exact Circle.coe_ne_zero _
  have hu : u 1 = 1 := by simp [u,div_self hn]
  have hm : HasDerivAt (fun w : ℂ => w * z) (z:ℂ) 1 := by
    simpa using (hasDerivAt_id (1:ℂ)).mul_const (z:ℂ)
  have ht : HasDerivAt G (deriv G (z:ℂ)) ((1:ℂ)*z) := by
    rw [one_mul]
    exact (hG.hol z).differentiableAt.hasDerivAt
  have hg : HasDerivAt u (deriv G (z:ℂ) * z / G z) 1 :=
    (ht.comp (1:ℂ) hm).div_const _
  have hl := HasDerivAt.clog hg (by rw [hu]; exact Complex.one_mem_slitPlane)
  rw [hu,div_one] at hl
  have hl' : HasDerivAt (fun w => Complex.log (u w))
      (deriv G (z:ℂ) * z / G z) ((1:ℝ):ℂ) := by simpa using hl
  apply ge_of_tendsto (hl'.real_of_complex.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [hs,self_mem_nhdsWithin] with s ht hs'
  change 1 < s at hs'
  rw [slope_def_field,Complex.ofReal_one,hu,Complex.log_one,Complex.zero_re,sub_zero,
    Complex.log_re]
  apply div_nonneg _ (sub_nonneg.mpr hs'.le)
  apply Real.log_nonneg
  unfold u
  rw [norm_div,hG.agrees,Circle.norm_coe,div_one]
  exact ht

theorem lift_deriv_pos (hG : Extends g G) (hH : Extends g.symm H)
    (hs : ∀ z : Circle, ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), 1 ≤ ‖G ((s:ℂ)*z)‖)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hl : ∀ t, proj (f t) = g (proj t)) (x : ℝ) :
    0 < deriv f x := by
  have h := hG.normal_nonneg (proj x) (hs _)
  rw [lift_deriv hG hf hl x,Complex.ofReal_re] at h
  refine h.lt_of_ne ?_
  intro hn
  have he := lift_deriv hG hf hl x
  rw [← hn,Complex.ofReal_zero] at he
  exact div_ne_zero (mul_ne_zero (hG.noncritical hH _) (Circle.coe_ne_zero _))
    (by rw [hG.agrees]; exact Circle.coe_ne_zero _) he

end
end ANNS.ChapterIII.Dynamics.Collar
