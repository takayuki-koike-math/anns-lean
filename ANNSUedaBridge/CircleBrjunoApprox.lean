module

public import ANNSUedaBridge.CircleBrjunoScales

/-! # ANNS III.3.11. An invariant for the infinitely many steps. -/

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

structure Approx (F : ℂ → ℂ) (θ t : ℝ) (i : ℕ) (H : ℂ → ℂ) : Prop where
  chart : Chart H (width θ t i) (movement θ t i) (variation θ i)
  error_le : ∀ z ∈ band (width θ t i), ‖error F H θ z‖ ≤ wt (level i) 64

theorem Room.start (h : Room θ t i)
    (b : ∀ z ∈ band (48*t), ‖F z - (z+θ)‖ ≤ wt (level i) 64) :
    Approx F θ t i id := by
  have x : 0 ≤ movement θ t i := sub_nonneg.mpr h.amount
  have y : 0 ≤ variation θ i := sub_nonneg.mpr h.deriv
  refine ⟨⟨h.radius.1,fun _ _ => analyticAt_id,?_,fun _ => rfl,?_,?_,?_⟩,
    fun z hz => b z (band_mono h.radius.2 hz)⟩
  · intro x
    exact conj_ofReal x
  · intro z _
    simpa using x
  · intro z _
    simpa using y
  · unfold variation
    linarith [reserve_nonneg θ i]

theorem Approx.ready (a : Approx F θ t i H) (h : Room θ t i) (g : Data V F θ (48*t)) :
    Ready V F H θ (48*t) (width θ t i) (movement θ t i) (variation θ i) (level i)
      (cutoff θ i) (debit θ i) := by
  refine ⟨g,a.chart,stage h.irr i,?_,?_,?_,(stage h.irr i).wt_le (by norm_num),a.error_le⟩
  · unfold width movement
    linarith [h.amount,h.pos,debit_le_reserve h.irr h.arith i]
  · unfold width
    linarith [h.pos,debit_le_reserve h.irr h.arith i]
  · unfold variation
    linarith [debit_le_reserve h.irr h.arith i]

theorem Approx.upgrade (a : Approx F θ t i H) (h : Room θ t i) (g : Data V F θ (48*t)) :
    ∃ K, Approx F θ t (i+1) K ∧ ∀ z ∈ band (36*t), ‖K z-H z‖ ≤ debit θ i := by
  obtain ⟨K,c,w,b⟩ := (a.ready h g).step
  have m := reserve_step h.irr h.arith i
  have e : width θ t i - 4*debit θ i = width θ t (i+1) := by unfold width;linarith
  rw [e,show movement θ t i + debit θ i = movement θ t (i+1) by unfold movement;linarith,
    show variation θ i + debit θ i = variation θ (i+1) by unfold variation;linarith] at c
  rw [e,← level_succ] at w
  rw [e] at b
  exact ⟨K,⟨c,w⟩,fun _ hz => b _ (narrow _ _ _ hz)⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
