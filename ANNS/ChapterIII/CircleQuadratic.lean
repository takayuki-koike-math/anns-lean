module

public import ANNS.ChapterIII.PshLocalization
public import ANNS.ChapterIII.HessianTrace

/-! # ANNS III.2.81. Circle averages of the linear and quadratic terms by quarter-turn symmetry. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Plane

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open InnerProductSpace
open scoped Laplacian

variable {U : Set ℂ} {f g : ℂ → ℝ} {x z : ℂ} {r ε : ℝ}

open Complex

theorem rotated (g : ℂ → ℝ) (r : ℝ) :
    circleAverage (fun z ↦ g (I * z)) 0 r = circleAverage g 0 r := by
  have h (t : ℝ) : circleMap 0 r (t + π / 2) = I * circleMap 0 r t := by
    rw [circleMap_zero,circleMap_zero,ofReal_add,add_mul,Complex.exp_add,ofReal_div,ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
    ring
  rw [circleAverage_eq_integral_add (f := g) (π/2),circleAverage_def]
  simp_rw [h]

theorem linear_average (L : ℂ →L[ℝ] ℝ) (r : ℝ) : circleAverage L 0 r = 0 := by
  have h := (rotated (fun z ↦ L (I*z)) r).trans (rotated L r)
  simp only [← mul_assoc,I_mul_I,neg_one_mul,map_neg] at h
  have he := circleAverage_fun_smul (f := L) (a := (-1:ℝ)) (c := 0) (R := r)
  simp only [neg_one_smul] at he
  rw [he] at h
  linarith

theorem quadratic_identity (T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) :
    T z z + T (I*z) (I*z) = ‖z‖^2 * (T 1 1 + T I I) := by
  have h (w : ℂ) : w.re • (1:ℂ) + w.im • I = w := by
    simpa only [Complex.real_smul,mul_one] using re_add_im w
  have hT (w : ℂ) : T w w = T (w.re • (1:ℂ) + w.im • I) (w.re • (1:ℂ) + w.im • I) := by
    rw [h]
  rw [hT z,hT (I*z),Complex.sq_norm,Complex.normSq_apply]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,I_mul_re,I_mul_im]
  ring

theorem quadratic_average (T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (r : ℝ) :
    circleAverage (fun z ↦ T z z) 0 r = r^2 * (T 1 1 + T I I) / 2 := by
  let q := fun z ↦ T z z
  have hq : Continuous q := T.continuous.clm_apply continuous_id
  have hi : Continuous (fun z ↦ q (I*z)) := hq.comp (continuous_const.mul continuous_id)
  have h := circleAverage_fun_add (c := 0) (R := r) hq.continuousOn.circleIntegrable'
    hi.continuousOn.circleIntegrable'
  rw [rotated q] at h
  rw [circleAverage_const_on_circle (a := r^2 * (T 1 1 + T I I)) (by
    intro z hz
    unfold q
    rw [quadratic_identity,mem_sphere_zero_iff_norm.mp hz,sq_abs])] at h
  change circleAverage q 0 r = _
  linarith

end ANNS.ChapterIII.Plurisubharmonic.Plane
