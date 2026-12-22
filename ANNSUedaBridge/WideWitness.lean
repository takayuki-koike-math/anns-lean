module

public import ANNSUedaBridge.WideOptimality

/-! # ANNS III.3.11. All strip and real regularity properties simultaneously. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

theorem ArbitrarilyClose.simultaneous {P : CircleDeg1Liftˣ → Prop}
    (a : ArbitrarilyClose θ P) (p : 0 < r) (e : 0 < ε) :
    ∃ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ), Wide V F θ r ∧
      AnalyticOnNhd ℝ (V:CircleDeg1Lift) univ ∧
      AnalyticOnNhd ℝ (↑V⁻¹:CircleDeg1Lift) univ ∧
      (∀ z ∈ band r, ‖F z - (z+θ)‖ < ε) ∧ P V := by
  let R := wideWidth r ε
  have q : 0 < R := (by norm_num : (0:ℝ)<2).trans_le (le_max_left _ _)
  have j : r ≤ R := by
    have w : 2*r ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  obtain ⟨V,F,b,t⟩ := (wide_iff_close θ P).mpr a R q
  refine ⟨V,F,⟨p,b.hol.mono (band_mono j),b.inj.mono (band_mono j),b.real,b.number⟩,
    b.real_analytic.1,b.real_analytic.2,?_,t⟩
  exact fun _ hz => b.small e le_rfl hz

theorem LocalObstruction.witness (a : LocalObstruction θ) (p : 0 < r) (e : 0 < ε) :
    ∃ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ), Wide V F θ r ∧
      AnalyticOnNhd ℝ (V:CircleDeg1Lift) univ ∧
      AnalyticOnNhd ℝ (↑V⁻¹:CircleDeg1Lift) univ ∧
      (∀ z ∈ band r, ‖F z - (z+θ)‖ < ε) ∧ ¬ RotationConjugate V θ :=
  ArbitrarilyClose.simultaneous a p e

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
