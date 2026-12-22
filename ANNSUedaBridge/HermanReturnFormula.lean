module

public import ANNSUedaBridge.HermanReturnChain
public import ANNSUedaBridge.ExternalTurns

/-! # ANNS III.3.11. Descent to an analytic conjugacy of the initial circle map. -/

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
open CircleKAM
variable {θ C : ℝ} {P : ℕ → CircleDeg1Liftˣ} {F : ℕ → ℂ → ℂ} {w : ℕ → ℝ}
  {g : Circle ≃ₜ Circle}

theorem CircleKAM.point_fract (x : ℝ) : point (Int.fract x) = point x := by
  rw [← point_add_int (Int.fract x) ⌊x⌋,Int.fract_add_floor]

/-- Global implication with explicit hypotheses on the geometry of
renormalization. There is no conjugacy or rotation-number hypothesis on
the later levels. -/
theorem remark_3_11_of_chain (h : IsHerman θ)
    (s : Herman.Chain θ P) (e : Herman.Estimates P F w)
    (p : 1 ≤ C) (b : ∀ᶠ n in atTop, Herman.Growth C (Herman.cost θ n) (w n) (w (n+1)))
    (j : ∀ x : ℝ, g (point x) = point ((P 0:CircleDeg1Lift) x)) :
    ∃ k : Circle ≃ₜ Circle, ∃ a : PreservesUnitOrientation k,
      Collar.RealAnalytic k a ∧ Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm ∧
      ∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z) := by
  obtain ⟨k,H,J,u,_,c,d,q⟩ := (s.linearizes h e p b).extensions j
  refine ⟨k,u,Collar.analytic_of_extensions c d u,⟨H,c.hol,c.agrees⟩,⟨J,d.hol,d.agrees⟩,?_⟩
  rw [Renormalization.alpha_zero,point_fract] at q
  exact q
end
end ANNS.ChapterIII.Dynamics
