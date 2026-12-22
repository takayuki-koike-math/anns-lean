module

public import ANNS.ChapterIII.WeightGrowth
public import ANNS.ChapterIII.PshRepresentative
public import ANNS.ChapterIII.PshLocalIntegrability
public import ANNS.ChapterIII.KernelLimits

/-! # ANNS III.2.113. A dimension-dependent comparison of a translated smoothing kernel with volume. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
open ComplexTangent Mollifier Representation
open scoped ENNReal
variable {n : ℕ} {U V : Set (H n)} {x y w z : H n} {s t A : ℝ}
    {u : H n → WithBot ℝ} {f : H n → ℝ}

/-- The factor includes the change from radius r to radius 2r. -/
def comparisonCost (n : ℕ) : ℝ :=
  (mass n)⁻¹ * 2 ^ Module.finrank ℝ (H n) * volume.real (ball (0 : H n) 1)

theorem cost_pos (n : ℕ) : 0 < comparisonCost n :=
  mul_pos (mul_pos (inv_pos.mpr (mass_pos n)) (by positivity))
    (Plurisubharmonic.ball_pos volume (0 : H n) zero_lt_one)

theorem kernel_le_cost (hr : 0 < r) (w y : H n) :
    rho r y ≤ comparisonCost n / volume.real (ball w (2*r)) := by
  have hv := Plurisubharmonic.ball_pos volume w (show 0 < 2*r by positivity)
  apply (le_div_iff₀ hv).mpr
  have hμ : volume.real (ball w (2*r)) ≤ volume.real (closedBall w (2*r)) :=
    measureReal_mono ball_subset_closedBall measure_closedBall_lt_top.ne
  have hle : rho r y ≤ (r ^ Module.finrank ℝ (H n))⁻¹ * (mass n)⁻¹ :=
    mul_le_mul_of_nonneg_left (kernel_upper _) (by positivity)
  apply (mul_le_mul hle hμ hv.le ((rho_nonneg hr y).trans hle)).trans
  rw [Measure.addHaar_real_closedBall volume w (by positivity),mul_pow,comparisonCost]
  have hp : r ^ Module.finrank ℝ (H n) ≠ 0 := pow_ne_zero _ hr.ne'
  exact le_of_eq (by field_simp)

theorem outside_zero (hr : 0 < r) (h : ball x r ⊆ V) (hy : y ∉ V) :
    rho r (x-y) = 0 := by
  apply rho_zero hr
  by_contra! h'
  exact hy (h (mem_ball.mpr (by rwa [dist_eq_norm_sub'])))

theorem translated_set (hr : 0 < r) (h : ball x r ⊆ V) :
    (∫ y in V, rho r (x-y)) = 1 :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hy => outside_zero hr h hy)).trans (translated_one _ hr)

theorem smooth_set (hr : 0 < r) (h : ball x r ⊆ V) (f : H n → ℝ) :
    smooth r f x = ∫ y in V, rho r (x-y) * f y := by
  rw [smooth_integral, setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun y hy => by rw [outside_zero hr h hy,zero_mul]

theorem kernel_integrable_on (x : H n) (V : Set (H n)) (hr : 0 < r) :
    IntegrableOn (fun y => rho r (x-y)) V volume := by
  have hc : Continuous (fun y => rho r (x-y)) :=
    (rho_smooth _).continuous.comp (continuous_const.sub continuous_id)
  have hk : HasCompactSupport (fun y => rho r (x-y)) := by
    apply HasCompactSupport.intro (isCompact_closedBall x r)
    exact fun _ hy => outside_zero hr ball_subset_closedBall hy
  exact (hc.integrable_of_hasCompactSupport hk).integrableOn

theorem kernel_mul_integrable (x : H n) (hr : 0 < r) (hf : IntegrableOn f V volume) :
    IntegrableOn (fun y => rho r (x-y) * f y) V volume := by
  have hc : Continuous (fun y => rho r (x-y)) :=
    (rho_smooth _).continuous.comp (continuous_const.sub continuous_id)
  apply Integrable.bdd_mul hf hc.aestronglyMeasurable (c := comparisonCost n /
    volume.real (ball x (2*r)))
  exact ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (rho_nonneg hr _)]
    exact kernel_le_cost hr _ _

theorem smooth_upper (hr : 0 < r) (hf : IntegrableOn f (ball x r) volume)
    (h : ∀ᵐ y ∂volume.restrict (ball x r), f y ≤ b) :
    smooth r f x ≤ b := by
  rw [smooth_set hr (Subset.refl (ball x r))]
  have hle := integral_mono_ae (kernel_mul_integrable x hr hf)
    ((kernel_integrable_on x (ball x r) hr).mul_const b)
    (h.mono fun y hy => mul_le_mul_of_nonneg_left hy (rho_nonneg hr (x-y)))
  rwa [integral_mul_const,translated_set hr (Subset.refl _),one_mul] at hle

theorem mean_cost (hr : 0 < r) (hw : w ∈ closedBall x r)
    (hf : IntegrableOn f (ball w (2*r)) volume)
    (h : ∀ᵐ y ∂volume.restrict (ball w (2*r)), f y ≤ b)
    (hm : volume.real (ball w (2*r)) * c ≤ ∫ y in ball w (2*r), f y) :
    b - smooth r f x ≤ comparisonCost n * (b-c) := by
  let V := ball w (2*r)
  have hs : ball x r ⊆ V := by
    intro y hy
    exact mem_ball.mpr ((dist_triangle y x w).trans_lt (by
      linarith [mem_ball.mp hy,mem_closedBall.mp hw,dist_comm x w]))
  have hv : 0 < volume.real V :=
    Plurisubharmonic.ball_pos volume _ (show 0 < 2*r by positivity)
  let d := comparisonCost n / volume.real V
  have hd : 0 ≤ d := div_nonneg (cost_pos _).le hv.le
  have hb : Integrable (fun _ => b) (volume.restrict V) :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hg : Integrable f (volume.restrict V) := hf
  have hi : Integrable (fun y => rho r (x-y) * b) (volume.restrict V) :=
    (kernel_integrable_on x V hr).mul_const b
  have hk : Integrable (fun y => rho r (x-y) * f y) (volume.restrict V) :=
    kernel_mul_integrable x hr hg
  have hle : (∫ y in V, rho r (x-y) * b - rho r (x-y) * f y) ≤
      ∫ y in V, d * (b - f y) := by
    apply integral_mono_ae (hi.sub hk) ((hb.sub hg).const_mul d)
    filter_upwards [h] with y hy
    change rho r (x-y) * b - rho r (x-y) * f y ≤ d * (b - f y)
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (kernel_le_cost hr w _) (sub_nonneg.mpr hy)
  rw [integral_sub hi hk,integral_mul_const,translated_set hr hs,one_mul,
    integral_const_mul,integral_sub hb hg,setIntegral_const,smul_eq_mul] at hle
  rw [smooth_set hr hs]
  apply hle.trans
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_left hm (volume.real V * b)) hd).trans
  rw [← mul_sub,← mul_assoc,show d * volume.real V = comparisonCost n from
    div_mul_cancel₀ _ hv.ne']

end ANNS.ChapterIII.MetricRegularization
