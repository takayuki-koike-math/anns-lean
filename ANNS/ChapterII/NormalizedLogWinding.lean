module

public import ANNS.ChapterII.AnnulusLogarithm

/-! # ANNS Exercise II.2(i). Winding of a normalized exponential path -/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval

namespace ANNS.ChapterII

namespace AnnularExponential

def phase (u : ℂˣ) : Circle := ⟨u.val / (‖u.val‖ : ℂ),by
  apply mem_sphere_zero_iff_norm.mpr
  rw [norm_div,Complex.norm_real, Real.norm_eq_abs,abs_norm, div_self (norm_ne_zero_iff.mpr u.ne_zero)]⟩

theorem phase_continuous : Continuous phase := by
  have h : Continuous (fun u : ℂˣ ↦ u.val / (‖u.val‖ : ℂ)) :=
    Units.continuous_val.div₀ (Complex.continuous_ofReal.comp Units.continuous_val.norm)
      (fun u ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr u.ne_zero))
  exact h.subtype_mk _

theorem phase_div (u v : ℂˣ) : phase (u / v) = phase u / phase v := by
  apply Circle.ext
  rw [Circle.coe_div]
  change (u / v).val / (‖(u / v).val‖ : ℂ) = u.val / (‖u.val‖ : ℂ) / (v.val / (‖v.val‖ : ℂ))
  rw [Units.val_div_eq_div_val, norm_div, Complex.ofReal_div, div_div_div_comm]

theorem phase_exp (z : ℂ) : phase (Exp z) = circleCover z.re := by
  apply Circle.ext
  change Complex.exp (z * period) / (‖Complex.exp (z * period)‖ : ℂ) =
    (Circle.exp (2 * Real.pi * z.re) : ℂ)
  have h : (z * period).im = 2 * Real.pi * z.re := by
    simp [period]
    ring
  rw [Complex.norm_exp, Complex.ofReal_exp, Circle.coe_exp, ← h, Complex.exp_mul_I,
    Complex.exp_eq_exp_re_mul_sin_add_cos (z * period), mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

def basedPhase (f : C(I, ℂˣ)) (hf : f 1 = f 0) : Path (1 : Circle) 1 where
  toFun t := phase (f t) / phase (f 0)
  continuous_toFun := (phase_continuous.comp f.continuous).div' continuous_const
  source' := div_self' _
  target' := by simp [hf]

theorem path_log (f : C(I, ℂˣ)) : ∃ G : C(I, ℂ), ∀ t, Exp (G t) = f t := by
  let γ : C(I, Nonzero) := ⟨nz ∘ f,continuous_nz.comp f.continuous⟩
  obtain ⟨z,hz⟩ := exp_surjective (f 0)
  have h : γ 0 = cover (z * period) := congrArg nz hz.symm
  let L := cov.liftPath γ (z * period) h
  refine ⟨⟨fun t ↦ L t / period,L.continuous.div_const _⟩,fun t ↦ Units.ext ?_⟩
  change Complex.exp (L t / period * period) = _
  rw [div_mul_cancel₀ _ period_ne]
  exact congrArg Subtype.val (congrFun (cov.liftPath_lifts γ _ h) t)

theorem winding_lift (f : C(I, ℂˣ)) (hf : f 1 = f 0)
    (G : C(I, ℂ)) (he : ∀ t, Exp (G t) = f t) :
    G 1 - G 0 = (winding (loopClass (basedPhase f hf)) : ℂ) := by
  have h : Exp (G 1 - G 0) = 1 := by rw [exp_sub,he,he,hf,div_self']
  obtain ⟨n,hn⟩ := (exp_one_iff _).mp h
  let g : C(I, ℝ) := ⟨fun t ↦ (G t - G 0).re, by fun_prop⟩
  have hg : circleCover ∘ g = basedPhase f hf := by
    funext t
    change circleCover (G t - G 0).re = phase (f t) / phase (f 0)
    rw [← phase_exp,exp_sub,he,he,phase_div]
  have h1 : g 1 = (n : ℝ) := by change (G 1 - G 0).re = _; rw [hn];simp
  rw [winding_eq_of_lift _ g n hg (by simp [g]) h1]
  exact hn

end AnnularExponential

end ANNS.ChapterII
