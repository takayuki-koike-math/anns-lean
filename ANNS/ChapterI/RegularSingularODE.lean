module

public import ANNS.ChapterI.BasicCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

/-! # ANNS I.4.15: the integrating-factor construction

The definitions follow Appendix pp. 812–813. Endpoint integrability is
proved from the positive exponent and continuity of F; it is not an input.
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology ContDiff

namespace ANNS.RegularSingularODE

noncomputable def weighted (a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := x ^ (a - 1) * F x
noncomputable def J (a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, weighted a F t
noncomputable def rho (a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (-J a F x) / x
noncomputable def kernel (a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := (Real.exp (-J a F x) - 1) / x
noncomputable def H (a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, kernel a F t
noncomputable def G (a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := 1 / x + weighted a F x

theorem J_zero (a : ℝ) (F : ℝ → ℝ) : J a F 0 = 0 := by simp [J]
theorem H_zero (a : ℝ) (F : ℝ → ℝ) : H a F 0 = 0 := by simp [H]

/-- A primitive is continuous up to the left endpoint whenever every compact initial
interval is integrable. This avoids imposing continuity on the singular integrand. -/
theorem continuousOn_primitive_Ico {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ R ∈ Ico (0 : ℝ) r, IntervalIntegrable f volume 0 R) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, f t) (Ico 0 r) := by
  intro x hx
  obtain ⟨R, hxR, hRr⟩ := exists_between hx.2
  have hR : 0 ≤ R := hx.1.trans hxR.le
  have hc := continuousOn_primitive_interval' (hf R ⟨hR, hRr⟩) left_mem_uIcc
  rw [uIcc_of_le hR] at hc
  apply (hc x ⟨hx.1, hxR.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxR)] with y hy hyR
  exact ⟨hy.1, hyR.le⟩

variable {a r : ℝ} {F : ℝ → ℝ}

theorem weighted_intervalIntegrable (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r))
    {R : ℝ} (hR : R ∈ Ico (0 : ℝ) r) : IntervalIntegrable (weighted a F) volume 0 R := by
  apply (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).mul_continuousOn
  rw [uIcc_of_le hR.1]
  exact hF.mono (fun _ ht => ⟨ht.1, lt_of_le_of_lt ht.2 hR.2⟩)

theorem continuousOn_J (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r)) :
    ContinuousOn (J a F) (Ico 0 r) :=
  continuousOn_primitive_Ico (fun _ hR => weighted_intervalIntegrable ha hF hR)

theorem continuousOn_weighted (hF : ContinuousOn F (Ico 0 r)) :
    ContinuousOn (weighted a F) (Ioo 0 r) := by
  apply ContinuousOn.mul _ (hF.mono Ioo_subset_Ico_self)
  exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx.1))

theorem hasDerivAt_J (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) r) : HasDerivAt (J a F) (weighted a F x) x := by
  have hc := continuousOn_weighted (a := a) hF
  exact integral_hasDerivAt_right (weighted_intervalIntegrable ha hF ⟨hx.1.le, hx.2⟩)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc x hx)
    (hc.continuousAt (Ioo_mem_nhds hx.1 hx.2))

theorem contDiffOn_J (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r)) :
    ContDiffOn ℝ 1 (J a F) (Ioo 0 r) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx => (hasDerivAt_J ha hF hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  apply contDiffOn_zero.mpr
  exact (continuousOn_weighted (a := a) hF).congr (fun x hx => (hasDerivAt_J ha hF hx).deriv)

/-- The explicit O(x^a) estimate used in the Appendix. -/
theorem abs_J_le {R C : ℝ} (ha : 0 < a)
    (hC : ∀ t ∈ Icc (0 : ℝ) R, |F t| ≤ C) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) R) :
    |J a F x| ≤ C * x ^ a / a := by
  have hb : IntervalIntegrable (fun t : ℝ => C * t ^ (a - 1)) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).const_mul C
  have hi := intervalIntegral.norm_integral_le_of_norm_le hx.1
    (f := weighted a F) (g := fun t : ℝ => C * t ^ (a - 1))
    (Eventually.of_forall (fun t ht => by
      rw [weighted, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      nlinarith [hC t ⟨ht.1.le, ht.2.trans hx.2⟩, Real.rpow_nonneg ht.1.le (a - 1)])) hb
  rw [intervalIntegral.integral_const_mul, ChapterI.mini_exercise_4_3_integral (by linarith),
    sub_add_cancel] at hi
  simpa only [Real.norm_eq_abs, J, mul_div_assoc] using hi

theorem abs_exp_sub_one_le_mul (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  have hh : ‖Complex.exp (u : ℂ) - 1‖ ≤ |u| * Real.exp |u| := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 1
  have he : Complex.exp (u : ℂ) - 1 = ((Real.exp u - 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

theorem continuousOn_kernel (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r)) :
    ContinuousOn (kernel a F) (Ioo 0 r) :=
  (((continuousOn_J ha hF).mono Ioo_subset_Ico_self).neg.rexp.sub continuousOn_const).div
    continuousOn_id (fun _ hx => ne_of_gt hx.1)

theorem kernel_intervalIntegrable (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r))
    {R : ℝ} (hR : R ∈ Ico (0 : ℝ) r) : IntervalIntegrable (kernel a F) volume 0 R := by
  obtain ⟨C, hC0, hC⟩ := (isCompact_Icc.bddAbove_image (hF.norm.mono
    (show Icc (0 : ℝ) R ⊆ Ico 0 r from fun t ht => ⟨ht.1, ht.2.trans_lt hR.2⟩))).exists_ge 0
  have hC' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) R) : |F t| ≤ C := hC _ ⟨t, ht, rfl⟩
  let B := C * R ^ a / a
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hR.1 a)) ha.le
  have hbound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) R) :
      ‖kernel a F t‖ ≤ (C / a * Real.exp B) * t ^ (a - 1) := by
    have ht0 : 0 ≤ t := ht.1.le
    have hJ := abs_J_le ha hC' ⟨ht.1.le, ht.2⟩
    have hJB : |J a F t| ≤ B := hJ.trans (by
      dsimp [B]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht.1.le ht.2 ha.le) hC0) ha.le)
    calc
      _ = |Real.exp (-J a F t) - 1| / t := by rw [kernel, Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
      _ ≤ (|J a F t| * Real.exp |J a F t|) / t := by
        exact div_le_div_of_nonneg_right (by
          simpa only [abs_neg] using abs_exp_sub_one_le_mul (-J a F t)) ht0
      _ ≤ ((C * t ^ a / a) * Real.exp B) / t := by
        apply div_le_div_of_nonneg_right _ ht0
        exact mul_le_mul hJ (Real.exp_le_exp.mpr hJB) (Real.exp_pos _).le
          (div_nonneg (mul_nonneg hC0 (Real.rpow_nonneg ht0 a)) ha.le)
      _ = (C / a * Real.exp B) * t ^ (a - 1) := by
        rw [Real.rpow_sub_one (ne_of_gt ht.1)]
        ring
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.1]
  apply Integrable.mono' ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).const_mul
    (C / a * Real.exp B)).1
  · exact ((continuousOn_kernel ha hF).mono
      (show Ioc (0 : ℝ) R ⊆ Ioo 0 r from fun _ ht => ⟨ht.1, ht.2.trans_lt hR.2⟩)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hbound t ht

theorem continuousOn_H (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r)) :
    ContinuousOn (H a F) (Ico 0 r) :=
  continuousOn_primitive_Ico (fun _ hR => kernel_intervalIntegrable ha hF hR)

theorem rho_pos (a : ℝ) (F : ℝ → ℝ) {x : ℝ} (hx : 0 < x) : 0 < rho a F x :=
  div_pos (Real.exp_pos _) hx

theorem hasDerivAt_rho (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) r) :
    HasDerivAt (rho a F) (-G a F x * rho a F x) x := by
  convert ((hasDerivAt_J ha hF hx).neg.exp.div (hasDerivAt_id x) (ne_of_gt hx.1)) using 1
  · rfl
  · dsimp [G, rho]
    field_simp [ne_of_gt hx.1]
    ring

theorem contDiffOn_kernel (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r)) :
    ContDiffOn ℝ 1 (kernel a F) (Ioo 0 r) :=
  (((contDiffOn_J ha hF).neg.exp).sub contDiffOn_const).div contDiffOn_id
    (fun _ hx => ne_of_gt hx.1)

theorem hasDerivAt_H (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) r) : HasDerivAt (H a F) (kernel a F x) x := by
  have hc := continuousOn_kernel ha hF
  exact integral_hasDerivAt_right (kernel_intervalIntegrable ha hF ⟨hx.1.le, hx.2⟩)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc x hx)
    (hc.continuousAt (Ioo_mem_nhds hx.1 hx.2))

theorem contDiffOn_H (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r)) :
    ContDiffOn ℝ 2 (H a F) (Ioo 0 r) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx => (hasDerivAt_H ha hF hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact (contDiffOn_kernel ha hF).congr (fun x hx => (hasDerivAt_H ha hF hx).deriv)

theorem hasDerivAt_log_add_H (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) r) :
    HasDerivAt (fun t => Real.log t + H a F t) (rho a F x) x := by
  convert (Real.hasDerivAt_log (ne_of_gt hx.1)).add (hasDerivAt_H ha hF hx) using 1
  dsimp [rho, kernel]
  ring

theorem log_add_H_ode (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) r) :
    deriv (deriv (fun t => Real.log t + H a F t)) x +
      G a F x * deriv (fun t => Real.log t + H a F t) x = 0 := by
  have he : deriv (fun t => Real.log t + H a F t) =ᶠ[𝓝 x] rho a F := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact (hasDerivAt_log_add_H ha hF ht).deriv
  rw [he.deriv_eq, (hasDerivAt_rho ha hF hx).deriv, (hasDerivAt_log_add_H ha hF hx).deriv]
  ring

/-- The integrating factor classifies all C2 solutions on the punctured interval. -/
theorem solution_eq_affine_log_add_H (hr : 0 < r) (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r))
    {χ : ℝ → ℝ} (hχ : ContDiffOn ℝ 2 χ (Ioo 0 r))
    (hode : ∀ x ∈ Ioo (0 : ℝ) r, deriv (deriv χ) x + G a F x * deriv χ x = 0) :
    ∃ A B : ℝ, ∀ x ∈ Ioo (0 : ℝ) r, χ x - A * (Real.log x + H a F x) = B := by
  have hχ' : ContDiffOn ℝ 1 (deriv χ) (Ioo 0 r) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hχ).2.2
  have hdχ (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) r) : HasDerivAt χ (deriv χ x) x :=
    ((hχ.differentiableOn (by norm_num) x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  have hddχ (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) r) :
      HasDerivAt (deriv χ) (-G a F x * deriv χ x) x := by
    have hh := ((hχ'.differentiableOn one_ne_zero x hx).differentiableAt
      (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
    convert hh using 1
    linarith [hode x hx]
  have hq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) r) :
      HasDerivAt (fun t => deriv χ t / rho a F t) 0 x := by
    convert (hddχ x hx).div (hasDerivAt_rho ha hF hx) (ne_of_gt (rho_pos a F hx.1)) using 1
    ring
  have hn : (Ioo (0 : ℝ) r).Nonempty := nonempty_Ioo.mpr hr
  obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0 : ℝ) r).isPreconnected
    (fun x hx => (hq x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hq x hx).deriv)
  have hz (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) r) :
      HasDerivAt (fun t => χ t - A * (Real.log t + H a F t)) 0 x := by
    have he : deriv χ x = A * rho a F x :=
      (div_eq_iff (ne_of_gt (rho_pos a F hx.1))).mp (hA x hx)
    convert (hdχ x hx).sub ((hasDerivAt_log_add_H ha hF hx).const_mul A) using 1
    linarith
  obtain ⟨B, hB⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0 : ℝ) r).isPreconnected
    (fun x hx => (hz x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hz x hx).deriv)
  exact ⟨A, B, hB⟩

/-- Continuity and the value at zero fix both constants in the punctured-interval solution. -/
theorem unique_H (hr : 0 < r) (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r))
    {K : ℝ → ℝ} (hK : ContinuousOn K (Ico 0 r)) (hK0 : K 0 = 0)
    (hK2 : ContDiffOn ℝ 2 K (Ioo 0 r))
    (hode : ∀ x ∈ Ioo (0 : ℝ) r, deriv (deriv (fun t => Real.log t + K t)) x +
      G a F x * deriv (fun t => Real.log t + K t) x = 0) : EqOn K (H a F) (Ico 0 r) := by
  have hlog : ContDiffOn ℝ 2 Real.log (Ioo (0 : ℝ) r) :=
    fun _ hx => (Real.contDiffAt_log.mpr (ne_of_gt hx.1)).contDiffWithinAt
  obtain ⟨A, B, hAB⟩ := solution_eq_affine_log_add_H hr ha hF (hlog.add hK2) hode
  have hI : Ico (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with x hx hxr
    exact ⟨hx.le, hxr⟩
  have hI' : Ioo (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with x hx hxr
    exact ⟨hx, hxr⟩
  have hlimK : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt, hK0] using (hK 0 ⟨le_rfl, hr⟩).mono_of_mem_nhdsWithin hI
  have hlimH : Tendsto (H a F) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt, H_zero] using ((continuousOn_H ha hF) 0 ⟨le_rfl, hr⟩).mono_of_mem_nhdsWithin hI
  have hA : A = 1 := by
    by_contra hn
    have hd : 1 - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
    have he : Real.log =ᶠ[𝓝[>] (0 : ℝ)] (fun x => (A * H a F x - K x + B) / (1 - A)) := by
      filter_upwards [hI'] with x hx
      apply (eq_div_iff hd).mpr
      have hh := hAB x hx
      nlinarith
    have ht := ((((tendsto_const_nhds (x := A)).mul hlimH).sub hlimK).add
      (tendsto_const_nhds (x := B))).div_const (1 - A)
    exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ (ht.congr' he.symm)
  have he : (fun x => K x - H a F x) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => B) := by
    filter_upwards [hI'] with x hx
    have hh := hAB x hx
    rw [hA] at hh
    linarith
  have hB : B = 0 := by
    have hh := tendsto_nhds_unique (hlimK.sub hlimH) (tendsto_const_nhds.congr' he.symm)
    simpa using hh.symm
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [hK0, H_zero]
  · have hh := hAB x ⟨hx0, hx.2⟩
    rw [hA, hB] at hh
    linarith

end ANNS.RegularSingularODE

namespace ANNS.ChapterI

/-- The complete existence clause of Mini-Exercise I.4.15, for the explicit Appendix formula.
The proof only needs a > 0, so the source's upper bound a ≤ 1 is unnecessary. -/
theorem miniExercise_4_15_exists {a r : ℝ} {F : ℝ → ℝ} (ha : 0 < a)
    (hF : ContinuousOn F (Ico 0 r)) :
    ContinuousOn (RegularSingularODE.H a F) (Ico 0 r) ∧
      RegularSingularODE.H a F 0 = 0 ∧ ContDiffOn ℝ 2 (RegularSingularODE.H a F) (Ioo 0 r) ∧
      ∀ x ∈ Ioo (0 : ℝ) r,
        deriv (deriv (fun t => Real.log t + RegularSingularODE.H a F t)) x +
          RegularSingularODE.G a F x * deriv (fun t => Real.log t + RegularSingularODE.H a F t) x = 0 :=
  ⟨RegularSingularODE.continuousOn_H ha hF, RegularSingularODE.H_zero a F,
    RegularSingularODE.contDiffOn_H ha hF, fun _ hx => RegularSingularODE.log_add_H_ode ha hF hx⟩

/-- ANNS Mini-Exercise I.4.15: existence and uniqueness on [0,r).
Uniqueness is equality on the source domain because functions are represented by extensions. -/
theorem miniExercise_4_15 {a r : ℝ} {F : ℝ → ℝ} (hr : 0 < r) (ha : 0 < a)
    (hF : ContinuousOn F (Ico 0 r)) :
    ∃ H : ℝ → ℝ, ContinuousOn H (Ico 0 r) ∧ H 0 = 0 ∧ ContDiffOn ℝ 2 H (Ioo 0 r) ∧
      (∀ x ∈ Ioo (0 : ℝ) r, deriv (deriv (fun t => Real.log t + H t)) x +
        RegularSingularODE.G a F x * deriv (fun t => Real.log t + H t) x = 0) ∧
      ∀ K : ℝ → ℝ, ContinuousOn K (Ico 0 r) → K 0 = 0 → ContDiffOn ℝ 2 K (Ioo 0 r) →
        (∀ x ∈ Ioo (0 : ℝ) r, deriv (deriv (fun t => Real.log t + K t)) x +
          RegularSingularODE.G a F x * deriv (fun t => Real.log t + K t) x = 0) → EqOn K H (Ico 0 r) := by
  obtain ⟨hcont, hzero, htwo, hode⟩ := miniExercise_4_15_exists ha hF
  exact ⟨RegularSingularODE.H a F, hcont, hzero, htwo, hode,
    fun _ hK hK0 hK2 he => RegularSingularODE.unique_H hr ha hF hK hK0 hK2 he⟩

end ANNS.ChapterI
