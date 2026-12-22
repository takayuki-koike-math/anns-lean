module

public import ANNSUedaBridge.CylinderEnvelope

/-! # ANNS III.3.12. Primitives from the lower end of a vertical line. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory


/-- A primitive based at the lower end of the real line. -/
def primitive (f : ℝ → ℂ) (y : ℝ) := ∫ t in Iic y, f t

theorem primitive_deriv (hc : Continuous f) (hi : ∀ y, IntegrableOn f (Iic y)) (y : ℝ) :
    HasDerivAt (primitive f) (f y) y := by
  have he : primitive f = fun x => (∫ t in (0:ℝ)..x, f t) + primitive f 0 := by
    ext1 x
    rw [← intervalIntegral.integral_Iic_sub_Iic (hi _) (hi _)]
    simp [primitive]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

def weighted (k : ℝ) (f : ℝ → ℂ) (t : ℝ) := (Real.exp (k*t) : ℂ) * f t

theorem Decays.weighted (d : Decays f M) (hk : 0 ≤ k) (y : ℝ) :
    IntegrableOn (Renormalization.weighted k f) (Iic y) := by
  have ht : Continuous (Renormalization.weighted k f) := by
    unfold Renormalization.weighted
    exact (by fun_prop : Continuous (fun t : ℝ => (Real.exp (k*t) : ℂ))).mul d.cont
  refine ((envelope_integral.1.const_mul (Real.exp (k*y) * M)).integrableOn).mono'
    ht.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht'
  rw [Renormalization.weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' hk)) (d.le _)
    (norm_nonneg _) (Real.exp_pos _).le

def lower (k : ℝ) (f : ℝ → ℂ) (y : ℝ) :=
  (Real.exp (-(k*y)) : ℂ) * primitive (weighted k f) y

theorem lower_deriv (d : Decays f M) (hk : 0 ≤ k) (y : ℝ) :
    HasDerivAt (lower k f) (f y - k * lower k f y) y := by
  have ht : Continuous (weighted k f) :=
    (by fun_prop : Continuous (fun t : ℝ => (Real.exp (k*t) : ℂ))).mul d.cont
  have h := (((hasDerivAt_id' y).const_mul k).neg.exp.ofReal_comp).mul
    (primitive_deriv ht (d.weighted hk) y)
  have he : (Real.exp (-(k*y)) : ℂ) * (Real.exp (k*y) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
  convert h using 1
  · rfl
  simp only [lower,weighted,mul_one,Complex.ofReal_mul,Complex.ofReal_neg]
  linear_combination -(f y) * he

end Renormalization
end
end ANNS.ChapterIII.Dynamics
