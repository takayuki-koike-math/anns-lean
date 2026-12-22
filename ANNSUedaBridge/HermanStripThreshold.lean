module

public import ANNSUedaBridge.HermanEarlyLimit
public import ANNSUedaBridge.WideThreshold

/-! # ANNS III.3.11. A linear bound for the width needed in the circle problem. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}
variable {K : ℕ → ℂ → ℂ}

/-- A sufficient threshold in turns. No claim of optimal constants is made. -/
def sufficientWidth (θ : ℝ) : ℝ := 96 * (384 * Herman.phi θ + 6912)

theorem threshold_large (h : Irrational θ) : 113 ≤ sufficientWidth θ := by
  unfold sufficientWidth
  linarith [gauge_nonneg h]

theorem threshold_linear (h : Irrational θ) :
    sufficientWidth θ ≤ 664000 * (1 + Herman.phi θ) := by
  unfold sufficientWidth
  linarith [gauge_nonneg h]

theorem Wide.reserve_chart (u : Wide V F θ r) (h : Irrational θ) (b : IsBrjuno θ)
    (l : 113 ≤ r) (p : 96 * reserve θ 0 ≤ r) :
    ∃ H, Chart H (r/3) (r/96) (1/2) ∧ ∀ z ∈ band (r/3), F (H z) = H (z+θ) := by
  have a : wideWidth (48*(r/96)) (Real.exp (-64)) ≤ r := by
    rw [wideWidth,Real.log_exp,max_le_iff,max_le_iff]
    exact ⟨by linarith,by linarith,by linarith⟩
  have t := first_scale h b (by linarith : 0 < r/96) (by linarith)
    u.number (u.hol.mono (band_mono (by linarith))) u.real
    (fun _ hz => (u.small (Real.exp_pos _) a hz).le)
  rwa [show 32*(r/96) = r/3 by ring] at t

theorem Wide.phi_chart (u : Wide V F θ r) (h : Irrational θ) (b : IsBrjuno θ)
    (p : sufficientWidth θ ≤ r) :
    ∃ H, Chart H (r/3) (r/96) (1/2) ∧ ∀ z ∈ band (r/3), F (H z) = H (z+θ) :=
  u.reserve_chart h b ((threshold_large h).trans p)
    ((mul_le_mul_of_nonneg_left (reserve_by_phi h b) (by norm_num : (0:ℝ) ≤ 96)).trans p)

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
