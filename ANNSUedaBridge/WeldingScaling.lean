module

public import ANNSUedaBridge.WeldingRegularity

/-! # ANNS III.3.11. Normalizing the actual radius of a Taylor series. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {θ : ℝ}

abbrev dilate (a : ℂ) := ContinuousLinearMap.mul ℂ ℂ a

theorem dilate_norm (a : ℂ) : ‖dilate a‖ₑ = ‖a‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,dilate,
    ContinuousLinearMap.opNorm_mul_apply]

theorem rescale_radius {p : Schroeder.Series} (h : HasFPowerSeriesAt f p 0)
    (ha : a ≠ 0) (e : p.radius = ‖a‖ₑ) : Maximal (fun z => f (a*z)) := by
  have h₁ : HasFPowerSeriesAt f p (dilate a 0) := by rwa [map_zero]
  let q := p.compContinuousLinearMap (dilate a)
  have t : HasFPowerSeriesAt (fun z => f (a*z)) q 0 := h₁.compContinuousLinearMap
  refine ⟨q,t,le_antisymm ?_ ?_⟩
  · have u : HasFPowerSeriesAt (fun z => f (a*z)) q (dilate a⁻¹ 0) := by rwa [map_zero]
    have v : HasFPowerSeriesAt f (q.compContinuousLinearMap (dilate a⁻¹)) 0 := by
      refine u.compContinuousLinearMap.congr (Eventually.of_forall fun z => ?_)
      change f (a*(a⁻¹*z)) = f z
      rw [mul_inv_cancel_left₀ ha]
    have b := q.div_le_radius_compContinuousLinearMap (dilate a⁻¹)
    rw [← h.eq_formalMultilinearSeries v,e,dilate_norm,eNorm_inv ha,
      ENNReal.div_eq_inv_mul, inv_inv, mul_comm] at b
    have i := (ENNReal.le_div_iff_mul_le (Or.inl (eNorm_ne_zero.mpr ha))
      (Or.inl (eNorm_ne_top))).mpr b
    rwa [ENNReal.div_self (eNorm_ne_zero.mpr ha) eNorm_ne_top] at i
  have b := p.div_le_radius_compContinuousLinearMap (dilate a)
  rwa [e,dilate_norm,ENNReal.div_self (eNorm_ne_zero.mpr ha) eNorm_ne_top] at b

end Welding
end
end ANNS.ChapterIII.Dynamics
