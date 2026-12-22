module

public import ANNSUedaBridge.ExternalTurns
public import ANNS.ChapterIII.CircleExternalConjugacy

/-! # ANNS III.3.11. Adapting an exterior map supplied on a neighborhood of a Siegel compactum. -/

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

variable {B : OpenPartialHomeomorph ℂ ℂ}

theorem ExternalFormula.of_branch (hh : Perez.Exterior K h) (a : Collar.Extends g G)
    (p : 1 < r) (v : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (B (h z)))
    (s : K ⊆ B.source) (e : EqOn B f B.source) :
    ExternalFormula f h g := by
  obtain ⟨t,b,u⟩ := hh.outer_collar B.open_source s
  refine ⟨G,min r t,lt_min p b,a,?_⟩
  intro z i j
  rw [v z i (lt_min_iff.mp j).1,e (u z i (lt_min_iff.mp j).2)]

theorem external_no_trace_of_compactum (b : ¬ IsBrjuno θ)
    (hh : Perez.Exterior K h) (hk : Perez.SiegelCompactum B K)
    (e : EqOn B (Quadratic.family θ) B.source) (sk : K ⊆ ball 0 (1/2))
    (a : Collar.Extends g G) (p : 1 < r)
    (v : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (B (h z)))
    {ℓ : Circle → Circle} (q : Surjective ℓ) (c : ∀ z, g (ℓ z) = ℓ (μ * z)) :
    ¬ Welding.HolomorphicTrace ℓ := by
  have iv : Quadratic.family θ '' K = K :=
    (image_congr (e.mono hk.branches.source).symm).trans hk.invariant
  exact external_no_trace b hh hk.compact hk.zero iv sk
    (ExternalFormula.of_branch hh a p v hk.branches.source e) q c

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
