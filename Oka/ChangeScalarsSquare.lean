module

public import Oka.ChangeScalarsFibre

/-! Tests for scalar extension from a commuting square of specializations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ChangeScalars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
variable [Module R M] [Module S N] [Module R P] [Module S Q]
variable {φ : R →+* S} (v : M →ₛₗ[φ] N)
open scoped TensorProduct

variable (a : M →ₗ[R] P) (b : N →ₗ[S] Q) (w : P → Q)
variable (e : ∀ x, b (v x) = w (a x)) (I : Ideal R) (J : Ideal S)
variable (ha : Function.Surjective a) (hw : Function.Surjective w)
variable (kb : LinearMap.ker b = J • (⊤ : Submodule S N))

include e ha hw in
theorem pass : Function.Surjective b := by
  intro y
  obtain ⟨t,rfl⟩ := hw y
  obtain ⟨x,rfl⟩ := ha t
  exact ⟨v x,e x⟩

include e ha hw kb in
theorem approximate (y : N) : ∃ x, y - v x ∈ J • (⊤ : Submodule S N) := by
  obtain ⟨t,ht⟩ := hw (b y)
  obtain ⟨x,rfl⟩ := ha t
  exact ⟨x,by rw [← kb,LinearMap.mem_ker,map_sub,e,ht,sub_self]⟩

include e ha hw kb in
theorem square_onto [Module.Finite S N] (hj : J ≤ Ring.jacobson S) :
    let _ := φ.toAlgebra
    Function.Surjective (extend v) :=
  onto v J hj (approximate v a b w e J ha hw kb)

include e ha kb in
theorem square_bijective [Module.Finite R M] [Module.Finite S N] [Module.Projective S N]
    (l : ∀ r ∈ I, φ r ∈ J) (r : ∀ s : S, ∃ t, s - φ t ∈ J)
    (hj : J ≤ Ring.jacobson S) (j : Function.Bijective w)
    (ka : LinearMap.ker a = I • (⊤ : Submodule R M)) :
    let _ := φ.toAlgebra
    Function.Bijective (extend v) := by
  refine bijective v I J l r hj (approximate v a b w e J ha j.2 kb) ?_
  intro x hx
  rw [← kb,LinearMap.mem_ker,e] at hx
  rw [← ka,LinearMap.mem_ker]
  apply j.1
  have z := e 0
  rw [map_zero,map_zero,map_zero] at z
  exact hx.trans z
end Oka.Grauert.ChangeScalars
