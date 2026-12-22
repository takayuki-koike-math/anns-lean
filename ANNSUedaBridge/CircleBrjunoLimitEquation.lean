module

public import ANNSUedaBridge.CircleBrjunoLimitChart

/-! # ANNS III.3.11. Passage to the limit in the conjugacy equation. -/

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
variable {K : ℕ → ℂ → ℂ}

theorem Solution.solves (a : Solution F θ t i K H) (g : Data V F θ (48*t)) (hz : z ∈ band (36*t)) :
    F (H z) = H (z+θ) := by
  have hh : H z ∈ band (48*t) := buffer hz (show 36*t+t ≤ 48*t by linarith [a.room.pos])
    (mem_closedBall.mpr (by rw [dist_eq_norm]; exact a.close hz))
  have l := ((g.hol _ hh).continuousAt.tendsto.comp (a.at_point hz)).sub (a.at_point (shifted hz θ))
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  exact le_of_tendsto_of_tendsto l.norm (tol_vanish i)
    (Eventually.of_forall fun n => (a.seq.genuine n).error_le _ (narrow _ _ _ hz))

theorem Room.conjugacy (h : Room θ t i) (g : Data V F θ (48*t))
    (b : ∀ z ∈ band (48*t), ‖F z - (z+θ)‖ ≤ wt (level i) 64) :
    ∃ H, Chart H (32*t) t (1/2) ∧ ∀ z ∈ band (32*t), F (H z) = H (z+θ) := by
  obtain ⟨K,p⟩ := h.sequence g b
  obtain ⟨H,l,e⟩ := p.limit h
  have a : Solution F θ t i K H := ⟨h,p,l,e⟩
  exact ⟨H,a.chart,fun z hz => a.solves g (band_mono (by linarith [h.pos]) hz)⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
