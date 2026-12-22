module

public import ANNSUedaBridge.ExternalRadius

/-! # ANNS III.3.11. All forward orbits from a common exterior collar are bounded. -/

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

/-- Transporting the radial orbits only uses the exterior identities.
No extension of h to the boundary is needed. -/
theorem orbit_all (b : Collar.Extends g G) (d : PreservesUnitOrientation k)
    (d' : PreservesUnitOrientation k.symm) (e : Collar.Extends k H)
    (j : Collar.Extends k.symm J) (l : ∀ z, g (k z) = k (μ * z))
    (p : 1 < r) (v : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r →
       h z ∈ ball 0 R ∧ f (h z) = h (G z)) :
    ∃ t : ℝ, 1 < t ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < t →
      ∀ n : ℕ, f^[n] (h z) ∈ ball 0 R := by
  obtain ⟨s,q,x⟩ := orbit_param b d e j l p
  obtain ⟨t,o,y⟩ := orbit_preimage d' e j q
  refine ⟨t,o,?_⟩
  intro z a u
  obtain ⟨w,w',i⟩ := y z a u
  have sub (n : ℕ) : ∃ c : ℂ, 1 < ‖c‖ ∧ ‖c‖ < s ∧ f^[n] (h z) = h (H c) := by
    induction n with
    | zero => exact ⟨J z,w,w',by rw [i,iterate_zero_apply]⟩
    | succ n ih =>
      obtain ⟨c,r₁,r₂,eq⟩ := ih
      obtain ⟨u₁,u₂,gc⟩ := x c r₁ r₂
      have t : ‖(μ:ℂ) * c‖ = ‖c‖ := by rw [norm_mul,Circle.norm_coe,one_mul]
      refine ⟨μ*c,by rwa [t],by rwa [t],?_⟩
      rw [iterate_succ_apply',eq,(v _ u₁ u₂).2,gc]
  intro n
  obtain ⟨c,r₁,r₂,eq⟩ := sub n
  obtain ⟨u₁,u₂,_⟩ := x c r₁ r₂
  rw [eq]
  exact (v _ u₁ u₂).1

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
