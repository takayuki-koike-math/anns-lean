module

public import ANNS.ChapterIII.RadialDifferentiation
public import ANNS.ChapterIII.RadialCoordinates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # ANNS III.2.22. The fundamental theorem of calculus on each radial segment -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

namespace Radial
open ExteriorAlgebra

open MeasureTheory
variable {b : H n} (h : StarConvex ℝ b (U : Set (H n)))

include h in
theorem time_derivative (k : ℕ) (f : Scalar U) (hx : x ∈ U)
    {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    HasDerivAt (integrand b (k+1) f x)
      (integrand b (k+1) (direction U (x-b) f) x t +
       (↑(k+1) : ℝ) • integrand b k f x t) t := by
  have hx' := path_mem h hx ht
  have hs : HasDerivAt (path b x) (x-b) t := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' t).smul_const (x-b)).const_add b)
  have hd := (scalar_diff f hx').hasFDerivAt.comp_hasDerivAt t hs
  have he := ((hasDerivAt_id' t).pow (k+1)).smul hd
  simp only [integrand,(direction_eq f (x-b) hx').eq_of_nhds,smul_smul]
  simpa only [Pi.pow_apply,Function.comp_apply,Nat.add_sub_cancel,mul_one] using! he

theorem fundamental (k : ℕ) (f : Scalar U) :
    fieldDerivative (coords U b) (mean h k f) + (↑(k+1) : ℂ) • mean h k f = f := by
  apply scalar_ext
  intro z hz
  change (fieldDerivative (coords U b) (mean h k f)).val z +
    (↑(k+1) : ℂ) • (mean h k f).val z = f.val z
  rw [fieldDerivative_eval b _ hz,← (direction_eq _ _ hz).eq_of_nhds,
    direction_mean,(mean_eq h _ _ hz).eq_of_nhds,(mean_eq h k f hz).eq_of_nhds,
    ← Complex.ofReal_natCast,Complex.coe_smul,← intervalIntegral.integral_smul]
  have h₁ := integrable h (k+1) (direction U (z-b) f) hz
  have h₂ : IntervalIntegrable (fun t ↦ (↑(k+1) : ℝ) • integrand b k f z t)
      MeasureTheory.volume 0 1 := (integrable h k f hz).smul (↑(k+1) : ℝ)
  rw [← intervalIntegral.integral_add h₁ h₂]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht ↦ time_derivative h k f hz ht) (h₁.add h₂)).trans ?_
  simp [integrand,path]

end Radial

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
