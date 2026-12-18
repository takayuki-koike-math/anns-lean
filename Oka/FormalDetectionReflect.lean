module

public import Oka.FormalDetectionCoordinates

/-! Reflection of spanning and independence by specified columns of a completed presentation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalDetection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {K I H : Type} [CommRing K] [Fintype I] [AddCommGroup H] [Module K H]
variable (J : Ideal K)

variable {W : Type} [AddCommGroup W] [Module (AdicCompletion J K) W]
variable (v : (I → K) →ₗ[K] H)
variable (g : AdicCompletion J H ≃ₗ[AdicCompletion J K] W)
variable (w : I → W) (e : ∀ i, g (AdicCompletion.of J H (v (Pi.single i 1))) = w i)

variable [IsLocalRing K] [IsNoetherianRing K] [Module.Finite K H] (hj : J ≠ ⊤)

include hj e

theorem detects :
    (Function.Injective (Fintype.linearCombination (AdicCompletion J K) w) ↔ Function.Injective v) ∧
    (Function.Surjective (Fintype.linearCombination (AdicCompletion J K) w) ↔ Function.Surjective v) := by
  rw [factor J v g w e,← injective J hj v,← surjective J hj v]
  have ep := (input J I).bijective
  have eg := g.bijective
  constructor
  · rw [Function.Injective.of_comp_iff eg.injective]
    refine ⟨fun t x y q => ?_,fun t => t.comp ep.injective⟩
    obtain ⟨x,rfl⟩ := ep.surjective x
    obtain ⟨y,rfl⟩ := ep.surjective y
    exact congrArg (input J I) (t q)
  · constructor
    · intro t x
      obtain ⟨z,h⟩ := t (g x)
      exact ⟨_,eg.injective h⟩
    exact fun t => eg.surjective.comp (t.comp ep.surjective)
end Oka.Grauert.FormalDetection
