module

public import ANNS.ChapterI.CircleFourierDerivatives

/-! # The derivative-integral norm of smooth periodic functions

Parseval and the actual derivative coefficient formula identify the exact
ANNS finite sum of derivative L² norms with the Fourier Hilbert norm.
This supplies the smooth-function side of the circle Fourier model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Classical

namespace ANNS.CircleSobolev

theorem continuous_memLp_period {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc 0 (2*Real.pi))) := by
  have hi : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) (2*Real.pi))) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have h : MemLp f 2 (volume.restrict (Icc (0 : ℝ) (2*Real.pi))) := by
    apply MemLp.of_bound hf.aestronglyMeasurable c
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hc x hx
  exact h.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

theorem periodicCoefficient_deriv_norm_sq {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2*Real.pi)) (m : ℕ) (n : ℤ) :
    ‖periodicCoefficient (iteratedDeriv m f) n‖^2=
      |(n : ℝ)|^(2*m)*‖periodicCoefficient f n‖^2 := by
  rw [periodicCoefficient_iteratedDeriv hf hp,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,mul_pow]
  have hn : ‖(n : ℂ)‖=|(n : ℝ)| := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  rw [hn,← pow_mul]
  congr 2
  omega

theorem smooth_periodic_weighted_hasSum {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2*Real.pi)) (k : ℕ) :
    HasSum (fun n ↦ weight k n*‖periodicCoefficient f n‖^2)
      (∑ m ∈ Finset.range (k+1),(2*Real.pi)⁻¹*∫ x in 0..2*Real.pi,‖iteratedDeriv m f x‖^2) := by
  have hm (m : ℕ) : HasSum (fun n ↦ ‖periodicCoefficient (iteratedDeriv m f) n‖^2)
      ((2*Real.pi)⁻¹*∫ x in 0..2*Real.pi,‖iteratedDeriv m f x‖^2) := by
    simpa only [periodicCoefficient,sub_zero,smul_eq_mul] using hasSum_sq_fourierCoeffOn
      circle_period_pos (continuous_memLp_period (ANNS.CircleOperators.iteratedDeriv_smooth hf m).continuous)
  have h := hasSum_sum (s := Finset.range (k+1)) (fun m _ ↦ hm m)
  convert h using 1
  funext n
  simp only [periodicCoefficient_deriv_norm_sq hf hp,weight_sum,Finset.sum_mul]

def smoothPeriodicToSpace (k : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2*Real.pi)) : Space k :=
  ofCoefficient k (periodicCoefficient f) (smooth_periodic_weighted_hasSum hf hp k).summable

theorem smoothPeriodicToSpace_coefficient (k : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2*Real.pi)) :
    coefficient k (smoothPeriodicToSpace k f hf hp)=periodicCoefficient f := coefficient_ofCoefficient _ _ _

theorem smoothPeriodicToSpace_norm_sq (k : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2*Real.pi)) :
    ‖smoothPeriodicToSpace k f hf hp‖^2=
      (∑ m ∈ Finset.range (k+1),(2*Real.pi)⁻¹*∫ x in 0..2*Real.pi,‖iteratedDeriv m f x‖^2) := by
  have h := coefficient_hasSum k (smoothPeriodicToSpace k f hf hp)
  rw [smoothPeriodicToSpace_coefficient] at h
  exact h.unique (smooth_periodic_weighted_hasSum hf hp k)

theorem smoothPeriodicToSpace_annsNorm_sq (k : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2*Real.pi)) :
    (annsNorm k (smoothPeriodicToSpace k f hf hp))^2=
      ∑ m ∈ Finset.range (k+1),∫ x in 0..2*Real.pi,‖iteratedDeriv m f x‖^2 := by
  rw [annsNorm,mul_pow,Real.sq_sqrt circle_period_pos.le,smoothPeriodicToSpace_norm_sq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← mul_assoc,mul_inv_cancel₀ circle_period_pos.ne',one_mul]

end ANNS.CircleSobolev
