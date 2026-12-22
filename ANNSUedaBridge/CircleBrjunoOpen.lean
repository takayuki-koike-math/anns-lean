module

public import ANNSUedaBridge.CircleBrjunoUnivalent

/-! # ANNS III.3.11. The open-strip formulation without any periodicity hypothesis in the complex domain. -/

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

/-- The open horizontal strip with half-width ν, in turns. -/
def strip (ν : ℝ) := {z : ℂ | |z.im| < ν}

theorem strip_open (ν : ℝ) : IsOpen (strip ν) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

theorem Room.local_chart (h : Room θ t i) (l : (V:CircleDeg1Lift).translationNumber = θ)
    (a : DifferentiableOn ℂ F (strip (64*t))) (m : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ))
    (b : ∀ z ∈ strip (64*t), ‖F z - (z+θ)‖ < wt (level i) 64) :
    ∃ H, Chart H (32*t) t (1/2) ∧ ∀ z ∈ band (32*t), F (H z) = H (z+θ) := by
  have p : 0 < 48*t := by linarith [h.pos]
  have v : band (48*t) ⊆ strip (64*t) :=
    fun z hz => (show |z.im| ≤ 48*t from hz).trans_lt (by linarith [h.pos])
  have g : AnalyticOnNhd ℂ F (band (48*t)) := fun z hz =>
    a.analyticAt ((strip_open _).mem_nhds (v hz))
  exact h.conjugacy (V := V) ⟨p,g,m,l,lift_period p.le g _ m,
    fun _ hz => (b _ (v hz)).le.trans (tol_small _)⟩ (fun _ hz => (b _ (v hz)).le)

theorem local_chart (h : Irrational θ) (b : IsBrjuno θ) (hr : 0 < ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ),
      (V:CircleDeg1Lift).translationNumber = θ →
      DifferentiableOn ℂ F (strip ν) → (∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) →
      (∀ z ∈ strip ν, ‖F z - (z+θ)‖ < ε) →
      ∃ H, Chart H (ν/2) (ν/64) (1/2) ∧ ∀ z ∈ band (ν/2), F (H z) = H (z+θ) := by
  obtain ⟨i,u⟩ := start_index h b (by positivity : 0 < ν/64)
  refine ⟨_,wt_pos (level i) 64,?_⟩
  intro V F e a m w
  have t := u.local_chart (F := F) e
  rw [show 64*(ν/64) = ν by ring,show 32*(ν/64) = ν/2 by ring] at t
  exact t a m w

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
