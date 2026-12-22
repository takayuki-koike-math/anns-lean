module

public import ANNSUedaBridge.HardyPrimitive

/-! # ANNS III.3.13. Identifying the primitive and the ordinary complex derivative. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℕ → ℂ}

theorem deriv_iff (a b : H) (s : ℕ) :
    deriv (realize (s+1) b) =ᶠ[𝓝 0] realize s a ↔
      ∀ n : ℕ, ((n:ℂ)+1)*coef (s+1) b (n+1) = coef s a n := by
  obtain ⟨r,t⟩ := series (s+1) b
  let L := ContinuousLinearMap.apply ℂ ℂ (1:ℂ)
  let p := L.compFormalMultilinearSeries (expansion (coef (s+1) b)).derivSeries
  have u : HasFPowerSeriesAt (deriv (realize (s+1) b)) p 0 :=
    (L.comp_hasFPowerSeriesOnBall t.fderiv).hasFPowerSeriesAt
  have e : ∀ n : ℕ, p.coeff n = ((n:ℂ)+1)*coef (s+1) b (n+1) := by
    intro n
    change ((expansion (coef (s+1) b)).derivSeries.coeff n) 1 = _
    rw [FormalMultilinearSeries.derivSeries_coeff_one,expansion_coeff,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [same_germ u (series s a)]
  constructor
  · intro h n
    rw [← e,h,expansion_coeff]
  intro h
  exact coefficient_ext fun n => (e n).trans ((h n).trans (congrFun (expansion_coeff _) n).symm)

theorem deriv_primitive (s : ℕ) (a : H) :
    deriv (realize (s+1) (primitive s a)) =ᶠ[𝓝 0] realize s a := by
  rw [deriv_iff]
  intro n
  rw [coef_primitive,shift,mul_div_cancel₀ _ (by exact_mod_cast (Nat.succ_ne_zero n))]

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
