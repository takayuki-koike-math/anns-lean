module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # ANNS II.3.98, II.3.107, II.3.110. Base change over a surjection is reduction modulo the kernel. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterII.Ringed.PointFiber

open scoped TensorProduct
universe u v w

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) (hs : Function.Surjective (algebraMap A B)) (hk : RingHom.ker (algebraMap A B) = I)
    (F : Type w) [AddCommGroup F] [Module A F]

def coeffEquiv : (A ⧸ I) ≃ₐ[A] B :=
  (Ideal.quotientEquivAlgOfEq A hk.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hs)

theorem coeffEquiv_mk (a : A) :
    coeffEquiv I hs hk (Ideal.Quotient.mk I a) = algebraMap A B a :=
  (coeffEquiv I hs hk).commutes a

def baseEquiv : (F ⧸ I • (⊤ : Submodule A F)) ≃ₗ[A] B ⊗[A] F :=
  (TensorProduct.quotTensorEquivQuotSMul F I).symm.trans
    ((coeffEquiv I hs hk).toLinearEquiv.rTensor F)

theorem baseEquiv_mk (a : A) (z : F) :
    baseEquiv I hs hk F (Submodule.Quotient.mk (a • z)) = algebraMap A B a ⊗ₜ[A] z := by
  rw [← TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
  simp only [baseEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.rTensor_tmul,AlgEquiv.toLinearEquiv_apply,coeffEquiv_mk]

theorem baseEquiv_one (z : F) :
    baseEquiv I hs hk F (Submodule.Quotient.mk z) = (1 : B) ⊗ₜ[A] z := by
  simpa only [one_smul,map_one] using baseEquiv_mk I hs hk F 1 z

end ANNS.ChapterII.Ringed.PointFiber
