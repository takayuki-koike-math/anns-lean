module

public import ANNSUedaBridge.HermanDerivativeCost
public import ANNSUedaBridge.CircleBrjunoScales

/-! # ANNS III.3.11. Starting at the first continued-fraction scale. -/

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

/-- A reserve of width, with no smallness assumption on its total cost. -/
structure InitialRoom (θ t : ℝ) : Prop where
  irr : Irrational θ
  arith : IsBrjuno θ
  pos : 0 < t
  total : reserve θ 0 ≤ t

structure Early (F : ℂ → ℂ) (θ t : ℝ) (i : ℕ) (H : ℂ → ℂ) : Prop where
  chart : Chart H (width θ t i) (movement θ t i) (slopeUsed i)
  error_le : ∀ z ∈ band (width θ t i), ‖error F H θ z‖ ≤ wt (level i) 64

theorem InitialRoom.amount (h : InitialRoom θ t) (i : ℕ) :
    reserve θ i ≤ t := (reserve_mono h.irr h.arith (Nat.zero_le i)).trans h.total

theorem InitialRoom.start (h : InitialRoom θ t)
    (b : ∀ z ∈ band (48*t), ‖F z - (z+θ)‖ ≤ wt (level 0) 64) :
    Early F θ t 0 id := by
  have x : 0 ≤ movement θ t 0 := sub_nonneg.mpr h.total
  have y : width θ t 0 ≤ 48*t := by unfold width; linarith [h.total,h.pos]
  have u : 0 < width θ t 0 := by unfold width; linarith [h.pos,reserve_nonneg θ 0]
  refine ⟨⟨u,fun _ _ => analyticAt_id,?_,fun _ => rfl,?_,?_,?_⟩,
    fun _ hz => b _ (band_mono y hz)⟩
  · exact fun x => conj_ofReal x
  · intro z _
    simpa using x
  · intro z _
    simp [slope_zero]
  · rw [slope_zero]; norm_num

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
