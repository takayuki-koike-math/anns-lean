module

public import ANNSUedaBridge.ExternalConfinement
public import ANNSUedaBridge.BrjunoYoccoz

/-! # ANNS III.3.11. Linearization at a fixed point enclosed by the compactum. -/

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
open Complex
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

theorem RotationConjugate.linearizes (a : RotationConjugate V θ)
    (πg : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x))
    (bg : Collar.Extends g G) (hh : Perez.Exterior K h)
    (hk : IsCompact K) (hz : 0 ∈ K) (iv : MapsTo f K K) (b : K ⊆ ball 0 R)
    (p : 1 < r) (eq : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → f (h z) = h (G z))
    (hf : DifferentiableOn ℂ f (ball 0 R)) (h0 : f 0 = 0) (hu : ‖deriv f 0‖ = 1) :
    ∃ k, Linearizing f (deriv f 0) k := by
  obtain ⟨_,d,t⟩ := a.confined πg bg hh hk hz iv b p eq
  have hR : 0 < R := by simpa using (mem_ball_zero_iff.mp (b hz))
  exact t.linearizes d hR hf h0 hu

theorem RotationConjugate.quadratic (a : RotationConjugate V θ)
    (πg : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x))
    (bg : Collar.Extends g G) (hh : Perez.Exterior K h)
    (hk : IsCompact K) (hz : 0 ∈ K) (iv : MapsTo (Quadratic.family θ) K K)
    (p : 1 < r) (eq : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → Quadratic.family θ (h z) = h (G z)) :
    Quadratic.Linearizable θ := by
  obtain ⟨R,b⟩ := hk.isBounded.subset_ball (0:ℂ)
  have t := a.linearizes πg bg hh hk hz iv b p eq
    (by unfold Quadratic.family; fun_prop) (Quadratic.zero θ)
    (by rw [Quadratic.first,SmallCycles.rot_norm])
  rwa [Quadratic.first] at t

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
