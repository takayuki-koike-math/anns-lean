module

public import ANNSUedaBridge.HermanEarlyChart

/-! # ANNS III.3.11. Large losses of width and small losses of slope. -/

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

theorem Early.ready (a : Early F θ t i H) (h : InitialRoom θ t) (g : Data V F θ (48*t)) :
    Ready V F H θ (48*t) (width θ t i) (movement θ t i) (slopeUsed i)
      (level i) (cutoff θ i) (debit θ i) (slopeCost i) := by
  refine ⟨g,a.chart,stage h.irr i,?_,?_,?_,slope_estimate i,a.error_le⟩
  · unfold width movement
    linarith [h.amount i,h.pos,debit_le_reserve h.irr h.arith i]
  · unfold width
    linarith [h.pos,debit_le_reserve h.irr h.arith i]
  · rw [slope_next]
    linarith [slope_max (i+1)]

theorem Early.step (a : Early F θ t i H) (h : InitialRoom θ t) (g : Data V F θ (48*t)) :
    ∃ L, Early F θ t (i+1) L := by
  obtain ⟨L,c,w,_⟩ := (a.ready h g).step
  have m := reserve_step h.irr h.arith i
  have e : width θ t i - 4*debit θ i = width θ t (i+1) := by unfold width; linarith
  rw [e,show movement θ t i + debit θ i = movement θ t (i+1) by unfold movement;linarith,
    slope_next] at c
  rw [e,← level_succ] at w
  exact ⟨L,c,w⟩

theorem InitialRoom.iterate (h : InitialRoom θ t) (g : Data V F θ (48*t))
    (b : ∀ z ∈ band (48*t), ‖F z - (z+θ)‖ ≤ wt (level 0) 64) (i : ℕ) :
    ∃ H, Early F θ t i H := by
  induction i with
  | zero => exact ⟨id,h.start b⟩
  | succ i ih =>
    obtain ⟨H,a⟩ := ih
    exact a.step h g

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
