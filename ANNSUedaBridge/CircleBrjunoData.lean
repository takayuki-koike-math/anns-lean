module

public import ANNSUedaBridge.CircleBrjunoTurn

/-! # ANNS III.3.11. The prescribed translation number and the vanishing of the residual at a real point. -/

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


def error (F H : ℂ → ℂ) (θ : ℝ) (z : ℂ) := F (H z) - H (z+θ)

/-- The analytic lift F on a closed substrip. The size restriction used
here is just a coarse upper bound for a Taylor estimate. -/
structure Data (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (θ R : ℝ) : Prop where
  pos : 0 < R
  hol : AnalyticOnNhd ℂ F (band R)
  lift : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)
  rotation : (V:CircleDeg1Lift).translationNumber = θ
  period : ∀ z ∈ band R, F (z+1) = F z + 1
  small : ∀ z ∈ band R, ‖F z - (z+θ)‖ ≤ 1

theorem Data.vanish (h : Data V F θ R) (c : Chart H r A B) :
    ∃ x : ℝ, error F H θ x = 0 := by
  obtain ⟨L,e⟩ := c.unit
  obtain ⟨x,hx⟩ := real_match V L
  refine ⟨x,sub_eq_zero.mpr ?_⟩
  rw [← e x,h.lift,hx,h.rotation,e,ofReal_add]

theorem Data.axis (h : Data V F θ R) (c : Chart H r A B) :
    OnAxis (error F H θ) := by
  intro x
  have t : conj (F (H x)) = F (H x) := by
    rw [← c.real.real x,h.lift,conj_ofReal]
  rw [error,map_sub,t,← ofReal_add,c.real]

theorem Chart.maps (c : Chart H r A B) (hz : z ∈ band r) : H z ∈ band (r+A) :=
  buffer hz le_rfl (mem_closedBall.mpr (by rw [dist_eq_norm]; exact c.near z hz))

theorem Chart.source (c : Chart H r A B) (h : r + A ≤ R) (hz : z ∈ band r) :
    H z ∈ band R := band_mono h (c.maps hz)

theorem Data.error_hol (h : Data V F θ R) (c : Chart H r A B) (l : r+A ≤ R) :
    AnalyticOnNhd ℂ (error F H θ) (band r) := by
  intro z hz
  exact ((h.hol _ (c.source l hz)).comp (c.analytic z hz)).sub
    ((c.analytic _ (shifted hz θ)).comp (f := fun z : ℂ => z+θ) (analyticAt_id.add analyticAt_const))

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
