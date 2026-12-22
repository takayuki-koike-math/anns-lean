module

public import ANNSUedaBridge.ExternalTorus

/-! # ANNS III.3.11. A surjective analytic semiconjugacy gives an invariant neighborhood. -/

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

/-- A surjective holomorphic semiconjugacy already supplies a forward
invariant neighborhood, with no differentiability of an inverse assumed. -/
theorem invariant_near_rim (b : Collar.Extends g G)
    (e : Collar.Extends ℓ H) (q : Surjective ℓ)
    (c : ∀ z : Circle, g (ℓ z) = ℓ (μ * z)) (p : 1 < r) :
    ∃ S : Set ℂ, MapsTo G S S ∧ S ⊆ ball 0 r ∧
      ∃ t : ℝ, 1 < t ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < t → z ∈ S := by
  let P (z : ℂ) := ‖H z‖ < r ∧ G (H z) = H (μ*z)
  have j (z : Circle) : ∀ᶠ w in 𝓝 (z:ℂ), P w := by
    have v : ‖H z‖ < r := by rwa [e.agrees,Circle.norm_coe]
    exact ((e.hol z).continuousAt.norm.eventually (gt_mem_nhds v)).and
      (b.conjugate e μ c z)
  refine ⟨H '' circularCore P,?_,?_,trace_covers e q (circularCore_mem j)⟩
  · rintro _ ⟨z,a,rfl⟩
    exact ⟨μ*z,circularCore_mul μ a,(circularCore_self a).2.symm⟩
  · rintro _ ⟨z,a,rfl⟩
    exact mem_ball_zero_iff.mpr (circularCore_self a).1

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
