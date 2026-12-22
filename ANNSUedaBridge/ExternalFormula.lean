module

public import ANNSUedaBridge.ExternalTransfer

/-! # ANNS III.3.11. Compatibility with the exterior formula of III.3.20. -/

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

/-- The exterior formula in the notation of III.3.20. The radius only
specifies a germ. Its size is not used as a quantitative input. -/
def ExternalFormula (f : ℂ → ℂ) (h : OpenPartialHomeomorph ℂ ℂ) (g : Circle ≃ₜ Circle) :=
  ∃ (G : ℂ → ℂ) (r : ℝ), 1 < r ∧ Collar.Extends g G ∧
    ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))

theorem no_reentry (hh : Perez.Exterior K h) (iv : f '' K = K)
    (sk : K ⊆ ball 0 R) (inj : InjOn f (ball 0 R))
    (a : 1 < ‖z‖) (b : h z ∈ ball 0 R) :
    f (h z) ∉ K := by
  intro i
  rw [← iv] at i
  obtain ⟨x,hx,e⟩ := i
  exact hh.avoids a (inj (sk hx) b e ▸ hx)

theorem ExternalFormula.collars (p : ExternalFormula f h g)
    (hh : Perez.Exterior K h) (iv : f '' K = K)
    (sk : K ⊆ ball 0 R) (inj : InjOn f (ball 0 R)) :
    ∃ (G : ℂ → ℂ) (r : ℝ), 1 < r ∧ Collar.Extends g G ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → 1 < ‖G z‖ ∧ f (h z) = h (G z) := by
  obtain ⟨G,r,d,v,j⟩ := p
  obtain ⟨t,b,u⟩ := hh.outer_collar isOpen_ball sk
  refine ⟨G,min r t,lt_min d b,v,?_⟩
  intro z a q
  obtain ⟨l,s⟩ := lt_min_iff.mp q
  have o := no_reentry hh iv sk inj a (u z a s)
  rw [j z a l]
  exact ⟨hh.inverse_outside o,(h.right_inv (show f (h z) ∈ h.target by rwa [hh.target])).symm⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
