module

public import ANNSUedaBridge.SchwarzianQuadratic

/-! # ANNS III.3.13. The exact divisor on the n-th coefficient. -/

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

namespace Schwarzian
variable {f g h u v : ℂ → ℂ} {x z μ : ℂ} {n : ℕ}

open Schroeder
variable {p q : Schroeder.Series} {a b : ℕ → ℂ} {c : ℝ}

def divide (μ : ℂ) (b : ℕ → ℂ) (n : ℕ) : ℂ := b n / (μ^(n+2)-1)

def action (μ : ℂ) (p : Schroeder.Series) : Schroeder.Series :=
  μ^2 • (p.compContinuousLinearMap (dilation μ)) - p

theorem action_coeff (μ : ℂ) (p : Schroeder.Series) (n : ℕ) :
    (action μ p).coeff n = (μ^(n+2)-1)*p.coeff n := by
  change μ^2 * (p.compContinuousLinearMap (dilation μ)).coeff n - p.coeff n = _
  rw [dilation_coeff,pow_add]
  ring

theorem D_series (μ : ℂ) (h : HasFPowerSeriesAt u p 0) :
    HasFPowerSeriesAt (D μ u) (action μ p) 0 :=
  ((scaled h μ).const_smul (c:=μ^2)).sub h

theorem D_iff (w : ∀ n : ℕ, 0 < n → μ^n ≠ 1) (h : HasFPowerSeriesAt u p 0)
    (k : HasFPowerSeriesAt v q 0) :
    D μ u =ᶠ[𝓝 0] v ↔ p.coeff = divide μ q.coeff := by
  rw [same_germ (D_series μ h) k]
  constructor
  · intro e
    ext1 n
    rw [divide,eq_div_iff (sub_ne_zero.mpr (w (n+2) (by omega))),mul_comm,← action_coeff,e]
  intro e
  apply coefficient_ext
  intro n
  rw [action_coeff,e,divide,mul_div_cancel₀ _ (sub_ne_zero.mpr (w (n+2) (by omega)))]

theorem D_injective (w : ∀ n : ℕ, 0 < n → μ^n ≠ 1)
    (a : AnalyticAt ℂ u 0) (b : AnalyticAt ℂ v 0)
    (e : D μ u =ᶠ[𝓝 0] D μ v) : u =ᶠ[𝓝 0] v := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  have c := D_series μ hq
  have r := ((D_iff w hp c).mp e).trans ((D_iff w hq c).mp EventuallyEq.rfl).symm
  exact (same_germ hp hq).mpr (coefficient_ext fun n => congrFun r n)

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
