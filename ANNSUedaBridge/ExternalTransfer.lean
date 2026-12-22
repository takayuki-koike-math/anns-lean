module

public import ANNSUedaBridge.ExternalInvariant

/-! # ANNS III.3.11. Boundedness of iterates needs no inverse of the analytic semiconjugacy. -/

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

theorem confined_of_trace (b : Collar.Extends g G)
    (e : Collar.Extends ℓ H) (q : Surjective ℓ)
    (c : ∀ z : Circle, g (ℓ z) = ℓ (μ * z)) (hh : Perez.Exterior K h)
    (hk : IsCompact K) (hz : 0 ∈ K) (iv : MapsTo f K K) (a : K ⊆ ball 0 R)
    (p : 1 < r) (w : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r →
      1 < ‖G z‖ ∧ f (h z) = h (G z)) :
    ∃ δ : ℝ, 0 < δ ∧ Transfer.Confined f δ R := by
  obtain ⟨u,v,y⟩ := hh.outer_collar isOpen_ball a
  obtain ⟨S,i,s,t,d,l⟩ := invariant_near_rim b e q c (lt_min p v)
  apply confinement_of_exterior hh hk hz iv a d
  intro z m m'
  have h₀ (n : ℕ) : ∃ x ∈ S, 1 < ‖x‖ ∧ f^[n] (h z) = h x := by
    induction n with
    | zero => exact ⟨z,l z m m',m,rfl⟩
    | succ n ih =>
      obtain ⟨x,hx,px,eq⟩ := ih
      obtain ⟨a₁,a₂⟩ := w x px (lt_min_iff.mp (mem_ball_zero_iff.mp (s hx))).1
      exact ⟨G x,i hx,a₁,by rw [iterate_succ_apply',eq,a₂]⟩
  intro n
  obtain ⟨x,hx,px,eq⟩ := h₀ n
  rw [eq]
  exact y x px (lt_min_iff.mp (mem_ball_zero_iff.mp (s hx))).2

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
