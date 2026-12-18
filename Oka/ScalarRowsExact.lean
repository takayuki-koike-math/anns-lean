module

public import Oka.ScalarRowsMatrix

/-! Right exactness in finite coordinates without a flatness hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ScalarRows
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct ChangeScalars
variable {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable (v : M →ₛₗ[φ] N)
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : I → M) (r : J → I → R)
open scoped TensorProduct

theorem onto (s : Function.Surjective (Fintype.linearCombination R w))
    (h : Function.Surjective (extend v)) :
    Function.Surjective (Fintype.linearCombination S (v ∘ w)) := by
  let _ := φ.toAlgebra
  intro x
  obtain ⟨z,rfl⟩ := h x
  obtain ⟨y,rfl⟩ := LinearMap.lTensor_surjective S s z
  exact ⟨_,(combine v w y).symm⟩

theorem relations (s : Function.Surjective (Fintype.linearCombination R w))
    (t : Function.Exact (Fintype.linearCombination R r) (Fintype.linearCombination R w))
    (h : Function.Injective (extend v)) :
    Function.Exact (Fintype.linearCombination S (fun j i => φ (r j i)))
      (Fintype.linearCombination S (v ∘ w)) := by
  let _ := φ.toAlgebra
  intro x
  obtain ⟨z,rfl⟩ := (piScalarRight R S S I).surjective x
  rw [← combine v w z,map_eq_zero_iff _ h,lTensor_exact S t s z]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(matrix r φ y).symm⟩
  · rintro ⟨y,he⟩
    obtain ⟨y,rfl⟩ := (piScalarRight R S S J).surjective y
    exact ⟨y,(piScalarRight R S S I).injective ((matrix r φ y).trans he)⟩

theorem exact_iff :
    Function.Exact (Fintype.linearCombination R r) (Fintype.linearCombination R w) ↔
      LinearMap.ker (Fintype.linearCombination R w) = Submodule.span R (Set.range r) := by
  rw [← Fintype.range_linearCombination]
  exact LinearMap.exact_iff
end Oka.Grauert.ScalarRows
