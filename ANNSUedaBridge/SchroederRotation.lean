module

public import ANNSUedaBridge.SchroederComposition

/-! # ANNS III.3.10. Coefficients of the linear substitution and the low degrees -/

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

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


variable {p q : Series}


def dilation (μ : ℂ) : ℂ →L[ℂ] ℂ := μ • ContinuousLinearMap.id ℂ ℂ

theorem dilation_apply (μ z : ℂ) : dilation μ z = μ * z := rfl

theorem dilation_coeff (p : Series) (μ : ℂ) (n : ℕ) :
    (p.compContinuousLinearMap (dilation μ)).coeff n = μ^n * p.coeff n := by
  change p n (fun _ => μ * 1) = _
  rw [mul_one,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul]

theorem comp_zero (p q : Series) : (p.comp q).coeff 0 = p.coeff 0 := by
  change (p.comp q 0) (fun _ => 1) = _
  rw [FormalMultilinearSeries.comp_coeff_zero']
  exact congrArg (p 0) (Subsingleton.elim _ _)

theorem comp_one (p q : Series) : (p.comp q).coeff 1 = p.coeff 1 * q.coeff 1 := by
  change (p.comp q 1) (fun _ => 1) = _
  rw [FormalMultilinearSeries.comp_coeff_one,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff,pow_one,smul_eq_mul,mul_comm]
  rfl

theorem scaled (hh : HasFPowerSeriesAt h q 0) (μ : ℂ) :
    HasFPowerSeriesAt (fun z => h (μ * z)) (q.compContinuousLinearMap (dilation μ)) 0 := by
  have u : HasFPowerSeriesAt h q (dilation μ 0) := by rwa [map_zero]
  exact u.compContinuousLinearMap

theorem same_germ (hf : HasFPowerSeriesAt f p 0) (hh : HasFPowerSeriesAt h q 0) :
    f =ᶠ[𝓝 0] h ↔ p = q := by
  refine ⟨fun he => (hf.congr he).eq_formalMultilinearSeries hh,?_⟩
  rintro rfl
  filter_upwards [hf.eventually_hasSum,hh.eventually_hasSum] with z h₁ h₂
  simpa only [zero_add] using h₁.unique h₂

end Schroeder

end
end ANNS.ChapterIII.Dynamics
