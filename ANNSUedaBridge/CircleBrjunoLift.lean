module

public import ANNSUedaBridge.CircleBrjunoOpen

/-! # ANNS III.3.11. Analytic conjugacy of the lifted maps. -/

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

/-- Local analytic linearization in the coordinate of turns. Includes
univalence on the half-strip and analyticity of the inverse real lift. -/
theorem lifted (h : Irrational θ) (b : IsBrjuno θ) (hr : 0 < ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ),
      (V:CircleDeg1Lift).translationNumber = θ →
      DifferentiableOn ℂ F (strip ν) → (∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) →
      (∀ z ∈ strip ν, ‖F z - (z+θ)‖ < ε) →
      ∃ (H : ℂ → ℂ) (L : CircleDeg1Liftˣ),
        Chart H (ν/2) (ν/64) (1/2) ∧ InjOn H (band (ν/2)) ∧
        (∀ z ∈ band (ν/2), F (H z) = H (z+θ)) ∧
        (∀ x : ℝ, (((L:CircleDeg1Lift) x):ℂ) = H x) ∧
        AnalyticOnNhd ℝ (L:CircleDeg1Lift) univ ∧
        AnalyticOnNhd ℝ (↑L⁻¹:CircleDeg1Lift) univ ∧
        ∀ x : ℝ, (V:CircleDeg1Lift) ((L:CircleDeg1Lift) x) = (L:CircleDeg1Lift) (x+θ) := by
  obtain ⟨ε,p,u⟩ := local_chart h b hr
  refine ⟨ε,p,?_⟩
  intro V F r a l w
  obtain ⟨H,c,m⟩ := u V F r a l w
  obtain ⟨L,e,s,t⟩ := c.real_unit
  refine ⟨H,L,c,c.univalent,m,e,s,t,?_⟩
  intro x
  apply Complex.ofReal_injective
  rw [← l,e x,m _ (real_mem c.pos.le x),e (x+θ),ofReal_add]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
