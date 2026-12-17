module

public import ANNS.ChapterIII.ThreeCoefficients
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod

/-! # ANNS III.2.23. The normalized area density on the affine line has total mass one -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.FubiniStudy

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ComplexOrder Matrix

open MeasureTheory

def density (z : ℂ) : ℝ := 2 / (1 + ‖z‖ ^ 2)^2

theorem radial_integral :
    (∫ r : ℝ in Ioi 0, 2*r/(1+r^2)^2) = 1 := by
  have hd (x : ℝ) (_ : x ∈ Ici (0:ℝ)) :
      HasDerivAt (fun r : ℝ ↦ -(1+r^2)⁻¹) (2*x/(1+x^2)^2) x := by
    have hh := (((hasDerivAt_id' x).pow 2).const_add 1).inv (by dsimp; positivity)
    convert hh.neg using 1
    simp [neg_div]
  have hl : Tendsto (fun r : ℝ ↦ -(1+r^2)⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ 1 + r^2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : 2 ≠ 0))
    simpa only [neg_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp ht).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd _ hl]
  · simp
  · intro r hr
    have : 0 < r := hr
    positivity

theorem plane_mass : (∫ z : ℂ, density z) = 2 * Real.pi := by
  rw [← Complex.integral_comp_polarCoord_symm]
  change (∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
    p.1 • density (Complex.polarCoord.symm p)) = _
  have he : (fun p : ℝ × ℝ ↦ p.1 • density (Complex.polarCoord.symm p)) =
      fun p ↦ (2*p.1/(1+p.1^2)^2) * (fun _ : ℝ ↦ (1:ℝ)) p.2 := by
    funext p
    rw [smul_eq_mul,density,Complex.norm_polarCoord_symm,sq_abs]
    ring
  rw [he,Measure.volume_eq_prod,setIntegral_prod_mul (fun r : ℝ ↦ 2*r/(1+r^2)^2)
    (fun _ : ℝ ↦ (1:ℝ)),radial_integral,
    setIntegral_const,Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  simp only [smul_eq_mul]
  ring

end ANNS.ChapterIII.FubiniStudy
