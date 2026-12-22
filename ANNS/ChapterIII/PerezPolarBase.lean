module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-! # ANNS III.3.22. Integrating a lower bound for the circle integral -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Real

namespace ANNS.ChapterIII.Dynamics.Perez.Polar

def point (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * (Circle.exp p.2 : ℂ)

theorem norm_point (p : ℝ × ℝ) (hp : 0 < p.1) : ‖point p‖ = p.1 := by
  rw [point, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp]

theorem point_continuous : Continuous point := by
  unfold point
  simp only [Circle.coe_exp]
  fun_prop

theorem on_rectangle (g : ℂ → ℝ) {ρ R : ℝ} (hρ : 0 < ρ) :
    (∫ z in {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R}, g z) =
      ∫ p in Icc ρ R ×ˢ Ioo (-π) π, p.1 * g (point p) := by
  let A := {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  let T := Ioi (0 : ℝ) ×ˢ Ioo (-π) π
  let B := Icc ρ R ×ˢ Ioo (-π) π
  let F (p : ℝ × ℝ) := p.1 * g (point p)
  have ha : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hbt : B ⊆ T := fun p hp => ⟨hρ.trans_le hp.1.1,hp.2⟩
  change (∫ z in A, g z) = ∫ p in B, F p
  rw [← integral_indicator ha, ← Complex.integral_comp_polarCoord_symm]
  change (∫ p in Complex.polarCoord.target, p.1 • A.indicator g (Complex.polarCoord.symm p)) = _
  rw [Complex.polarCoord_target]
  have he : EqOn (fun p : ℝ × ℝ => p.1 • A.indicator g (Complex.polarCoord.symm p))
      (B.indicator F) T := by
    intro p hp
    have heq : Complex.polarCoord.symm p = point p := by
      rw [Complex.polarCoord_symm_apply,point,Circle.coe_exp,Complex.exp_ofReal_mul_I]
    have heiff : point p ∈ A ↔ p ∈ B := by
      change (ρ ≤ ‖point p‖ ∧ ‖point p‖ ≤ R) ↔ p.1 ∈ Icc ρ R ∧ p.2 ∈ Ioo (-π) π
      rw [norm_point p hp.1, and_iff_left hp.2]
      rfl
    change p.1 • A.indicator g (Complex.polarCoord.symm p) = B.indicator F p
    rw [heq, smul_eq_mul]
    by_cases h : p ∈ B
    · rw [indicator_of_mem h,indicator_of_mem (heiff.mpr h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt heiff.mp h),mul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) he,
    setIntegral_indicator (measurableSet_Icc.prod measurableSet_Ioo),inter_eq_self_of_subset_right hbt]

/-- Radial integration of a lower bound for each angular integral. -/
theorem integrate_circles (g : ℂ → ℝ) (f : ℝ → ℝ) {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : ρ ≤ R)
    (hg : ContinuousOn g {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R})
    (hf : ContinuousOn f (Icc ρ R))
    (hc : ∀ r ∈ Icc ρ R, f r ≤
      ∫ θ in Ioo (-π) π, g ((r : ℂ) * (Circle.exp θ : ℂ))) :
    (∫ r in ρ..R, r * f r) ≤ ∫ z in {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R}, g z := by
  let F (p : ℝ × ℝ) := p.1 * g (point p)
  have hF : ContinuousOn F (Icc ρ R ×ˢ Icc (-π) π) := by
    refine continuous_fst.continuousOn.mul (hg.comp point_continuous.continuousOn ?_)
    intro p hp
    change ρ ≤ ‖point p‖ ∧ ‖point p‖ ≤ R
    rw [norm_point p (hρ.trans_le hp.1.1)]
    exact hp.1
  have hi : IntegrableOn F (Icc ρ R ×ˢ Ioo (-π) π) (volume.prod volume) :=
    (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      fun _ hp => ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  have hleft : Integrable F ((volume.restrict (Icc ρ R)).prod
      (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]
    exact hi
  rw [intervalIntegral.integral_of_le hR,← integral_Icc_eq_integral_Ioc,
    on_rectangle g hρ,Measure.volume_eq_prod ℝ ℝ,setIntegral_prod F hi]
  have hrf : ContinuousOn (fun r => r * f r) (Icc ρ R) := continuousOn_id.mul hf
  refine setIntegral_mono_on (hrf.integrableOn_compact isCompact_Icc)
    hleft.integral_prod_left measurableSet_Icc ?_
  intro r hr
  change r * f r ≤ ∫ θ in Ioo (-π) π, r * g ((r : ℂ) * (Circle.exp θ : ℂ))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hc r hr) (hρ.le.trans hr.1)

end ANNS.ChapterIII.Dynamics.Perez.Polar
