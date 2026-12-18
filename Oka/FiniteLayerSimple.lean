module

public import Oka.FiniteLayerInduction

/-! Tensoring the inclusion of a cyclic layer and describing the quotient on elements. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FiniteLayer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R : Type} [CommRing R] {A B E : Type} [AddCommGroup A] [Module R A]
variable [AddCommGroup B] [Module R B] [AddCommGroup E] [Module R E]
open scoped TensorProduct

variable (I : Ideal R)

theorem unit_onto : Function.Surjective (fun x : A => (1 : R ⧸ I) ⊗ₜ[R] x) := by
  intro z
  let e := (TensorProduct.quotTensorEquivQuotSMul A I).symm
  obtain ⟨y,rfl⟩ := e.surjective z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x,(TensorProduct.quotTensorEquivQuotSMul_symm_mk I x).symm⟩

theorem unit_ker (x : A) :
    (1 : R ⧸ I) ⊗ₜ[R] x = 0 ↔ x ∈ I • (⊤ : Submodule R A) := by
  rw [← TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    map_eq_zero_iff _ (TensorProduct.quotTensorEquivQuotSMul A I).symm.injective,
    Submodule.Quotient.mk_eq_zero]

variable {I} (L : Submodule R E) (t : (R ⧸ I) ≃ₗ[R] L)

def generator : E := L.subtype (t 1)

theorem cyclic_onto : Function.Surjective (fun x : A => (t 1) ⊗ₜ[R] x) := by
  intro z
  obtain ⟨y,rfl⟩ := (t.rTensor A).surjective z
  obtain ⟨x,rfl⟩ := unit_onto I y
  exact ⟨x,rfl⟩

theorem simple_ker [Module.Flat R A] (x : A) :
    generator L t ⊗ₜ[R] x = 0 ↔ x ∈ I • (⊤ : Submodule R A) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := A)
    L.subtype L.subtype_injective
  change L.subtype.rTensor A (t.rTensor A ((1 : R ⧸ I) ⊗ₜ[R] x)) = 0 ↔ _
  rw [map_eq_zero_iff _ h,map_eq_zero_iff _ (t.rTensor A).injective,unit_ker]

theorem simple_exact :
    Function.Exact (fun x : A => generator L t ⊗ₜ[R] x) (L.mkQ.rTensor A) := by
  intro z
  rw [rTensor_exact A (LinearMap.exact_subtype_mkQ L) L.mkQ_surjective z]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := cyclic_onto L t y
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(t 1) ⊗ₜ[R] x,rfl⟩
end Oka.Grauert.FiniteLayer
