module

public import ANNSUedaBridge.CircleBrjunoLocal

/-! # ANNS III.3.11. Univalent degree one lifts and periodic displacement. -/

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

/-- A real degree-one homeomorphism with a univalent holomorphic extension
to a neighbourhood of a closed strip. Injectivity is required on the strip. -/
structure Wide (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (θ r : ℝ) : Prop where
  pos : 0 < r
  hol : AnalyticOnNhd ℂ F (band r)
  inj : InjOn F (band r)
  real : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)
  number : (V:CircleDeg1Lift).translationNumber = θ

def motion (F : ℂ → ℂ) (θ : ℝ) (z : ℂ) := F z - (z+θ)

theorem Wide.axis (a : Wide V F θ r) : OnAxis (motion F θ) := by
  intro x
  rw [motion,a.real,← ofReal_add,map_sub,conj_ofReal,conj_ofReal]

theorem Wide.vanish (a : Wide V F θ r) : ∃ x : ℝ, motion F θ x = 0 := by
  obtain ⟨x,hx⟩ := (V:CircleDeg1Lift).exists_eq_add_translationNumber
    (CircleDeg1Lift.toOrderIso V).continuous
  exact ⟨x,by rw [motion,a.real,hx,a.number,ofReal_add,sub_self]⟩

theorem Wide.hol_motion (a : Wide V F θ r) : AnalyticOnNhd ℂ (motion F θ) (band r) :=
  fun _ h => (a.hol _ h).sub (analyticAt_id.add analyticAt_const)

theorem Wide.period (a : Wide V F θ r) (hz : z ∈ band r) :
    motion F θ (z+1) = motion F θ z := by
  rw [motion,lift_period a.pos.le a.hol _ a.real _ hz,motion]
  abel

theorem Wide.translate (a : Wide V F θ r) (hz : z ∈ band r) (n : ℤ) :
    motion F θ (z+n) = motion F θ z := by
  have p : Periodic (fun x : ℝ => motion F θ (z+x)) 1 := by
    intro x
    dsimp only
    rw [ofReal_add,ofReal_one,← add_assoc]
    exact a.period (shifted hz x)
  simpa using p.int_mul n 0

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
