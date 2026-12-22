module

public import ANNS.ChapterIII.CircleUnivalent

/-! # Exterior side of an orientation-preserving real analytic circle map -/

@[expose] public section

open Filter Function Topology Set Metric

namespace ANNS.ChapterIII.Dynamics.Collar

noncomputable section

variable {g : Circle ≃ₜ Circle} {hg : PreservesUnitOrientation g} {G : ℂ → ℂ}

private theorem exponential_deriv {f : ℝ → ℝ} {x c : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y : ℝ => (Circle.exp (c * f y) : ℂ))
      ((Circle.exp (c * f x) : ℂ) * ((c:ℂ) * deriv f x * Complex.I)) x := by
  simpa only [Circle.coe_exp,Complex.ofReal_mul] using
    ((hf.hasDerivAt.const_mul c).ofReal_comp.mul_const Complex.I).cexp

/-- Angular speed of the lift equals the normal expansion along the circle. -/
theorem radial_derivative (ha : RealAnalytic g hg) (hG : Extends g G) (z : Circle) :
    0 < (deriv G (z:ℂ) * z / G z).re := by
  let f : CircleDeg1Lift := unitOrientationLift hg
  have hf : Differentiable ℝ f := fun x => (ha.1 x).differentiableAt
  have hi : Differentiable ℝ (↑(unitOrientationLift hg)⁻¹ : CircleDeg1Lift) :=
    fun x => (ha.2 x).differentiableAt
  let c := 2 * Real.pi
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by unfold c; positivity)
  obtain ⟨x,hx⟩ : ∃ x : ℝ, Circle.exp (c * x) = z := by
    obtain ⟨y,hy⟩ := unitCircleEquiv.surjective z
    exact ⟨turn y,by rw [← unitCircleEquiv_coe,coe_turn,hy]⟩
  let p : ℝ → ℂ := fun t => Circle.exp (c * t)
  have hp : HasDerivAt p (p x * ((c:ℂ)*Complex.I)) x := by
    simpa [p] using (exponential_deriv (f := id) (x := x) (c := c) differentiableAt_id)
  have hm : HasDerivAt G (deriv G (p x)) (p x) :=
    (hG.hol (Circle.exp (c*x))).differentiableAt.hasDerivAt
  have heq : G ∘ p = (fun y => (Circle.exp (c * f y) : ℂ)) := by
    funext y
    change G (Circle.exp (c*y)) = _
    rw [hG.agrees,show Circle.exp (c * f y) = g (Circle.exp (c*y)) from unitOrientationLift_projection hg y]
  have hm' := hm.comp x hp
  rw [heq] at hm'
  have hco := hm'.unique (exponential_deriv (c := c) (hf x))
  have he : (Circle.exp (c*f x) : ℂ) = G z := by
    rw [show Circle.exp (c * f x) = g (Circle.exp (c*x)) from unitOrientationLift_projection hg x,
      hx,hG.agrees]
  rw [he,show p x = (z:ℂ) from congrArg (fun w : Circle => (w:ℂ)) hx] at hco
  have hn : G z ≠ 0 := by rw [hG.agrees]; exact Circle.coe_ne_zero _
  have hd : deriv G (z:ℂ)*z / G z = ((deriv f x:ℝ):ℂ) := by
    rw [div_eq_iff hn]
    apply mul_right_cancel₀ (mul_ne_zero hc Complex.I_ne_zero)
    linear_combination hco
  rw [hd,Complex.ofReal_re]
  exact Denjoy.positive_derivative _ hf hi x

/-- A condition holding locally at each circle point holds simultaneously
at s z for every unit z and every real s sufficiently close to one. -/
theorem uniform_radial {P : ℝ → Circle → Prop}
    (hp : ∀ z : Circle, ∀ᶠ w in 𝓝 ((1:ℝ),z), P w.1 w.2) :
    ∀ᶠ s : ℝ in 𝓝 (1:ℝ), ∀ z : Circle, P s z := by
  let U := interior {w : ℝ × Circle | P w.1 w.2}
  have hU : ({1} : Set ℝ) ×ˢ (Set.univ : Set Circle) ⊆ U := by
    rintro ⟨s,z⟩ ⟨hs,_⟩
    change s = 1 at hs
    subst s
    exact mem_interior_iff_mem_nhds.mpr (hp z)
  obtain ⟨V,W,hV,_,hv,hw,ht⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hU
  filter_upwards [hV.mem_nhds (hv (Set.mem_singleton 1))] with s hs z
  exact interior_subset (ht (show (s,z) ∈ V ×ˢ W from ⟨hs,hw (mem_univ _)⟩))

theorem uniform_circle {P : ℂ → Prop}
    (hp : ∀ z : Circle, ∀ᶠ w in 𝓝 (z:ℂ), P w) :
    ∀ᶠ s : ℝ in 𝓝 (1:ℝ), ∀ z : Circle, P ((s:ℂ)*z) := by
  apply uniform_radial
  intro z
  have hc : Continuous (fun w : ℝ × Circle => (w.1:ℂ) * w.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      ((show Continuous (fun u : Circle => (u:ℂ)) from continuous_subtypeVal).comp continuous_snd)
  have ht := hc.tendsto ((1:ℝ),z)
  simp only [Complex.ofReal_one,one_mul] at ht
  exact ht.eventually (hp z)

private theorem radial_positive (ha : RealAnalytic g hg) (hG : Extends g G) :
    ∀ᶠ s : ℝ in 𝓝 (1:ℝ), ∀ z : Circle, AnalyticAt ℂ G ((s:ℂ) * z) ∧
      0 < (deriv G ((s:ℂ)*z) * z / G z).re := by
  apply uniform_radial
  intro z
  let p : ℝ × Circle := (1,z)
  let pr := fun w : ℝ × Circle => (w.2:ℂ)
  let m := fun w : ℝ × Circle => (w.1:ℂ)*pr w
  have hp : m p = (z:ℂ) := by simp [m,pr,p]
  have hc : Continuous pr := (show Continuous (fun u : Circle => (u:ℂ)) from
    continuous_subtypeVal).comp continuous_snd
  have hm : Continuous m := (Complex.continuous_ofReal.comp continuous_fst).mul hc
  have hz : AnalyticAt ℂ G (m p) := by rw [hp]; exact hG.hol z
  have hn : G (pr p) ≠ 0 := by change G z ≠ 0; rw [hG.agrees]; exact Circle.coe_ne_zero _
  have ht : ContinuousAt (fun w => (deriv G (m w) * pr w / G (pr w)).re) p :=
    Complex.continuous_re.continuousAt.comp (f :=
      fun w => deriv G (m w) * pr w / G (pr w))
      (((hz.deriv.continuousAt.comp hm.continuousAt).mul hc.continuousAt).div
        ((hG.hol z).continuousAt.comp (f := pr) (hc.continuousAt (x := p))) hn)
  have hr : 0 < (deriv G (m p) * pr p / G (pr p)).re := by
    rw [hp]
    exact radial_derivative ha hG z
  exact ((hm.tendsto p).eventually hz.eventually_analyticAt).and
    (ht.eventually (lt_mem_nhds hr))

/-- For s > 1 close enough to 1 the image of radius s lies entirely
on the exterior side of the unit circle. -/
theorem exterior (ha : RealAnalytic g hg) (hG : Extends g G) :
    ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), ∀ z : Circle, 1 < ‖G ((s:ℂ) * z)‖ := by
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (radial_positive ha hG)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (1:ℝ) hδ)]
    with s hs hd z
  change 1 < s at hs
  change dist s 1 < δ at hd
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hs)] at hd
  let u := fun t : ℝ => (G ((t:ℂ)*z)/G z).re
  let D := fun t : ℝ => (deriv G ((t:ℂ)*z) * z / G z).re
  have hp (t : ℝ) (ht : t ∈ Icc 1 s) : HasDerivAt u (D t) t ∧ 0 < D t := by
    obtain ⟨h₁,h₂⟩ := hb (y := t) (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]) z
    have hmul : HasDerivAt (fun w : ℂ => w * z) (z:ℂ) t := by
      simpa using (hasDerivAt_id (t:ℂ)).mul_const (z:ℂ)
    have hfun : HasDerivAt (fun w : ℂ => G (w*z)/G z) (deriv G ((t:ℂ)*z) * z / G z) t :=
      (h₁.differentiableAt.hasDerivAt.comp (t:ℂ) hmul).div_const _
    exact ⟨hfun.real_of_complex,h₂⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope u D hs
    (fun t ht => (hp t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hp t (Ioo_subset_Icc_self ht)).1)
  have h₃ := (hp c (Ioo_subset_Icc_self hc)).2
  have hg1 : G z ≠ 0 := by rw [hG.agrees]; exact Circle.coe_ne_zero _
  have hu : u 1 = 1 := by simp [u,div_self hg1]
  have hh : 0 < u s - 1 := by
    rw [he,hu] at h₃
    exact (div_pos_iff.mp h₃).elim And.left (fun h => False.elim ((sub_pos.mpr hs).not_ge h.2.le))
  unfold u at hh
  have hnorm := lt_of_lt_of_le (sub_pos.mp hh) (Complex.re_le_norm _)
  rw [norm_div, hG.agrees, Circle.norm_coe, div_one] at hnorm
  exact hnorm

end
end ANNS.ChapterIII.Dynamics.Collar
