module

public import ANNSUedaBridge.ExternalFormula

/-! # ANNS III.3.11. Transfer using only a surjective analytic trace. -/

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

variable {ℓ : Circle → Circle}

theorem ExternalFormula.linearizes (p : ExternalFormula f h g)
    (hh : Perez.Exterior K h) (hk : IsCompact K) (hz : 0 ∈ K) (iv : f '' K = K)
    (sk : K ⊆ ball 0 R) (inj : InjOn f (ball 0 R))
    (hf : DifferentiableOn ℂ f (ball 0 R)) (h0 : f 0 = 0) (hu : ‖deriv f 0‖ = 1)
    (a : Surjective ℓ) (c : ∀ z, g (ℓ z) = ℓ (μ * z)) (v : Welding.HolomorphicTrace ℓ) :
    ∃ k, Linearizing f (deriv f 0) k := by
  obtain ⟨G,r,d,o,w⟩ := p.collars hh iv sk inj
  obtain ⟨H,u,l⟩ := v
  have m : MapsTo f K K := image_subset_iff.mp iv.subset
  have hR : 0 < R := by simpa using (mem_ball_zero_iff.mp (sk hz))
  obtain ⟨δ,j,b⟩ := confined_of_trace o (show Collar.Extends ℓ H from ⟨u,l⟩)
    a c hh hk hz m sk d w
  exact b.linearizes j hR hf h0 hu

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
