module

public import ANNS.ChapterIII.MaximalPowerBound
public import ANNS.ChapterIII.RadialThreshold

/-! # ANNS III.2.63. Local integrability for the radial power weight and the maximal ideal criterion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.WeightedIntegral

open Filter Set Metric MeasureTheory Hardy
open scoped Topology Classical ENat NNReal ENNReal

variable {ι : Type} [Fintype ι] {f g : W ι → ℂ} {r s C a b : ℝ} {k n : ℕ}

open Oka.HolGerm Oka.Grauert.Cut
variable [Nonempty ι]

omit [Nonempty ι] in
theorem radial_bound {v : W ι} (hv : v ≠ 0) (h : ‖f v‖ ≤ C * ‖v‖ ^ k) (a : ℝ) :
    ‖radialWeight a f v‖ ≤ C^2 * (‖v‖ ^ ((k : ℝ)*2 + (-2*a))) := by
  have hn := norm_pos_iff.mpr hv
  rw [radialWeight,Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_add hn,
    Real.rpow_natCast_mul hn.le,Real.rpow_two,← mul_assoc,← mul_pow]
  gcongr

theorem radial_small (ha : 0 ≤ a) (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn (radialWeight a f) (ball 0 r) ↔
      ofFun f hf ∈ maximal (W ι) ^ threshold a (Fintype.card ι) := by
  obtain ⟨s,hs,hF⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf.eventually_analyticAt
  by_cases hm : ofFun f hf ∈ maximal (W ι) ^ threshold a (Fintype.card ι)
  · obtain ⟨C,_,hc⟩ := growth_bound hf hm
    obtain ⟨t,ht,hb⟩ := Metric.eventually_nhds_iff_ball.mp hc
    filter_upwards [Ioo_mem_nhdsGT (lt_min hs ht)] with r hr
    refine iff_of_true ?_ hm
    have hr' := lt_min_iff.mp hr.2
    have hct : ContinuousOn f (ball 0 r) := fun v hv ↦
      (show AnalyticAt ℂ f v from hF (ball_subset_closedBall (ball_subset_ball hr'.1.le hv))).continuousAt.continuousWithinAt
    have hmeas : AEStronglyMeasurable (radialWeight a f) (volume.restrict (ball 0 r)) :=
      ((hct.norm.pow 2).aestronglyMeasurable measurableSet_ball).mul
        (measurable_norm.pow_const _).aestronglyMeasurable
    refine ((radial_power (ι := ι) ha le_rfl hr.1).const_mul (C^2)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae
      (show ∀ᵐ z : W ι, z ≠ 0 by simp [ae_iff])] with v hv hv'
    exact radial_bound hv' (hb v (ball_subset_ball hr'.2.le hv)) _
  filter_upwards [Ioo_mem_nhdsGT hs] with r hr
  exact iff_of_false (fun h ↦ hm (necessary_ideal hr.1 ha
    (fun _ hv ↦ hF (closedBall_subset_closedBall hr.2.le hv)) h)) hm

end ANNS.ChapterIII.WeightedIntegral
