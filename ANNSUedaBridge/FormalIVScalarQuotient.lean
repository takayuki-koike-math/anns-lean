module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # ANNS IV.2.16. Extension by a surjection of scalar rings -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open scoped TensorProduct
namespace Scalar
variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C]
variable (M : Type) [AddCommGroup M] [Module A M]

def quotientRing (f : Surjective (algebraMap A C)) :
    (A ⧸ RingHom.ker (algebraMap A C)) ≃ₗ[A] C :=
  LinearMap.quotKerEquivOfSurjective (Algebra.linearMap A C) f

theorem quotientRing_one (f : Surjective (algebraMap A C)) : quotientRing f 1 = 1 := by
  change algebraMap A C 1 = 1
  exact map_one _

def quotientModule (f : Surjective (algebraMap A C)) :
    (M ⧸ (RingHom.ker (algebraMap A C) • (⊤ : Submodule A M))) ≃ₗ[A] C ⊗[A] M :=
  (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker (algebraMap A C))).symm.trans
    (TensorProduct.congr (quotientRing f) (LinearEquiv.refl A M))

theorem quotientModule_mk (f : Surjective (algebraMap A C)) (z : M) :
    quotientModule M f (Submodule.Quotient.mk z) = 1 ⊗ₜ[A] z := by
  rw [quotientModule,LinearEquiv.trans_apply,TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    TensorProduct.congr_tmul,quotientRing_one]
  rfl

variable {M}
theorem unit_onto (f : Surjective (algebraMap A C)) :
    Surjective (fun z : M => (1 : C) ⊗ₜ[A] z) := by
  intro t
  obtain ⟨v,rfl⟩ := (quotientModule M f).surjective t
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact ⟨z,(quotientModule_mk M f z).symm⟩

theorem unit_zero (f : Surjective (algebraMap A C)) (z : M) :
    (1 : C) ⊗ₜ[A] z = 0 ↔ z ∈ RingHom.ker (algebraMap A C) • (⊤ : Submodule A M) := by
  rw [← quotientModule_mk M f,(quotientModule M f).map_eq_zero_iff,Submodule.Quotient.mk_eq_zero]

end Scalar

end ANNS.ChapterIV.SteinLimit
