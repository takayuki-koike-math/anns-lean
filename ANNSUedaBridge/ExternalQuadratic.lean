module

public import ANNSUedaBridge.ExternalTraceCriterion
public import ANNSUedaBridge.WeldingQuadratic

/-! # ANNS III.3.11. Non-Brjuno angles and external maps of the quadratic family. -/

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

open SmallCycles

/-- In particular no differentiable inverse or prescribed degree of the
analytic trace is required. Its rotation may be arbitrary. -/
theorem external_no_trace (b : ¬ IsBrjuno θ)
    (hh : Perez.Exterior K h) (hk : IsCompact K) (hz : 0 ∈ K)
    (iv : Quadratic.family θ '' K = K) (sk : K ⊆ ball 0 (1/2))
    (p : ExternalFormula (Quadratic.family θ) h g)
    {ℓ : Circle → Circle} (a : Surjective ℓ) (c : ∀ z, g (ℓ z) = ℓ (μ * z)) :
    ¬ Welding.HolomorphicTrace ℓ := by
  intro t
  have l := p.linearizes hh hk hz iv sk (Welding.polynomial_inj _)
    (Welding.polynomial_hol _ _).differentiableOn
    (Quadratic.zero θ) (by rw [Quadratic.first,rot_norm]) a c t
  rw [Quadratic.first] at l
  exact b (Quadratic.Linearizable.brjuno l)

theorem external_no_conjugacy (b : ¬ IsBrjuno θ)
    (hh : Perez.Exterior K h) (hk : IsCompact K) (hz : 0 ∈ K)
    (iv : Quadratic.family θ '' K = K) (sk : K ⊆ ball 0 (1/2))
    (p : ExternalFormula (Quadratic.family θ) h g)
    (πg : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) :
    ¬ RotationConjugate V θ := by
  intro a
  obtain ⟨k,H,_,_,_,e,_,l⟩ := a.extensions πg
  exact external_no_trace b hh hk hz iv sk p k.surjective l ⟨H,e.hol,e.agrees⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
