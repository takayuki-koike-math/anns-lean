module

public import ANNSUedaBridge.HermanGermCircle
public import ANNSUedaBridge.ExternalInvariant

/-! # ANNS III.3.11. An invariant neighborhood in any prescribed collar. -/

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
namespace Herman
open CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {θ D s t u r R ε : ℝ} {V W : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ}
  {z w : ℂ} {x : ℝ} {g : Circle ≃ₜ Circle} {μ : Circle} {ℓ : Circle → Circle} {S : Set ℂ}
theorem invariant_subcollar (b : Collar.Extends g G)
    (e : Collar.Extends ℓ H) (q : Surjective ℓ)
    (c : ∀ z : Circle, g (ℓ z) = ℓ (μ * z)) (p : ∀ z : Circle, S ∈ 𝓝 (z:ℂ)) :
    ∃ U : Set ℂ, MapsTo G U U ∧ U ⊆ S ∧ ∀ z : Circle, U ∈ 𝓝 (z:ℂ) := by
  let P (z : ℂ) := H z ∈ S ∧ G (H z) = H (μ*z)
  have j (z : Circle) : ∀ᶠ w in 𝓝 (z:ℂ), P w := by
    have v : S ∈ 𝓝 (H z) := by rw [e.agrees]; exact p (ℓ z)
    exact ((e.hol z).continuousAt.eventually v).and (b.conjugate e μ c z)
  refine ⟨H '' circularCore P,?_,?_,?_⟩
  · rintro _ ⟨z,a,rfl⟩
    exact ⟨μ*z,circularCore_mul μ a,(circularCore_self a).2.symm⟩
  · rintro _ ⟨z,a,rfl⟩
    exact (circularCore_self a).1
  intro z
  obtain ⟨u,rfl⟩ := q z
  rw [← e.agrees]
  exact trace_open e q u (image_mem_map (circularCore_mem j u))
end Herman
end
end ANNS.ChapterIII.Dynamics
