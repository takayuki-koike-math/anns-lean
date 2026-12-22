module

public import ANNSUedaBridge.HermanLateStart
public import ANNSUedaBridge.CircleBrjunoLimitEquation
public import ANNSUedaBridge.CircleBrjunoIdentity

/-! # ANNS III.3.11. Pass from the full-width reserve to a convergent tail. -/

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

theorem InitialRoom.conjugacy (h : InitialRoom θ t) (g : Data V F θ (48*t))
    (b : ∀ z ∈ band (48*t), ‖F z - (z+θ)‖ ≤ wt (level 0) 64) :
    ∃ H, Chart H (32*t) t (1/2) ∧ ∀ z ∈ band (32*t), F (H z) = H (z+θ) := by
  obtain ⟨i,_,r,a⟩ := h.late g b
  obtain ⟨K,p⟩ := a.process r g
  obtain ⟨H,l,e⟩ := p.limit r
  have w : Solution F θ t i K H := ⟨r,p,l,e⟩
  exact ⟨H,w.chart,fun z hz => w.solves g (band_mono (by linarith [h.pos]) hz)⟩

/-- A uniform sup-norm threshold at fixed width, once the total
loss fits. The input is an analytic lift, without an injectivity assumption
away from the real axis. -/
theorem first_scale (h : Irrational θ) (b : IsBrjuno θ) (p : 0 < t)
    (a : reserve θ 0 ≤ t)
    (n : (V:CircleDeg1Lift).translationNumber = θ)
    (v : AnalyticOnNhd ℂ F (band (48*t)))
    (u : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ))
    (m : ∀ z ∈ band (48*t), ‖F z - (z+θ)‖ ≤ Real.exp (-64)) :
    ∃ H, Chart H (32*t) t (1/2) ∧ ∀ z ∈ band (32*t), F (H z) = H (z+θ) := by
  have r : InitialRoom θ t := ⟨h,b,p,a⟩
  have l : 0 < 48*t := by positivity
  have t₀ : wt (level 0) 64 = Real.exp (-64) := by simp [wt,level]
  rw [← t₀] at m
  exact r.conjugacy (V:=V)
    ⟨l,v,u,n,lift_period l.le v _ u,fun z hz => (m z hz).trans (tol_small 0)⟩ m

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
