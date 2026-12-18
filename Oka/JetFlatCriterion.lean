module

public import Oka.JetFlatTransfer

/-! Flatness over a Noetherian local base detected by one flat module with the same reductions in every order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetFlat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct IsLocalRing
open scoped TensorProduct
variable {R : Type} [CommRing R] {F M N : Type}
variable [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable (I : Ideal R) (f : F →ₗ[R] M)

variable [IsLocalRing R] [IsNoetherianRing R]
variable (S : Type) [CommRing S] [Algebra R S] [IsLocalRing S] [IsNoetherianRing S]
variable [IsLocalHom (algebraMap R S)] [Module.Flat R F]

include S in
theorem flat [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    (d : Dense (maximalIdeal R) f) (q : Reflects (maximalIdeal R) f) :
    Module.Flat R M := by
  apply (Flatness.flat_iff_maximal S).mpr
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact Flatness.tensor_separated S x (kernel_order _ f d q hx)

theorem flat_algebra (g : F →ₗ[R] S)
    (d : ∀ n : ℕ, ∀ y : S, ∃ x : F, y - g x ∈
      (maximalIdeal R ^ n).map (algebraMap R S))
    (q : ∀ n : ℕ, ∀ x : F, g x ∈ (maximalIdeal R ^ n).map (algebraMap R S) →
      x ∈ maximalIdeal R ^ n • (⊤ : Submodule R F)) :
    Module.Flat R S := by
  refine flat g S ?_ ?_
  · intro n y
    rw [Ideal.smul_top_eq_map]
    exact d n y
  · intro n x h
    rw [Ideal.smul_top_eq_map] at h
    exact q n x h
end Oka.Grauert.JetFlat
