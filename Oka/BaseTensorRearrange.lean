module

public import Oka.BaseTensorRings

/-! Tensor associativity transports the ring comparison to the old coefficient module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra S B] {φ : R →+* S} (ψ : A →+* B)
variable (w : A →ₛₗ[φ] B) (e : ∀ a, w a = ψ a)
variable {E : Type} [AddCommGroup E] [Module S E]
open scoped TensorProduct

def rearrange (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (h : Function.Bijective (compare w E)) :
    res φ E ⊗[R] M ≃+ res ψ (B ⊗[S] E) ⊗[A] M :=
  (TensorProduct.comm R (res φ E) M).toAddEquiv.trans
    ((AlgebraTensorModule.cancelBaseChange R A A M (res φ E)).symm.toAddEquiv.trans
      (((ringEquiv ψ w e h).lTensor M).trans (TensorProduct.comm A M _)).toAddEquiv)

variable {M N : Type} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
variable [AddCommGroup N] [Module S N] [Module B N] [IsScalarTower S B N]

theorem rearrange_tmul (h : Function.Bijective (compare w E)) (y : res φ E) (x : M) :
    rearrange ψ w e M h (y ⊗ₜ[R] x) =
      (show res ψ (B ⊗[S] E) from (1 : B) ⊗ₜ[S] (show E from y)) ⊗ₜ[A] x := by
  change TensorProduct.comm A M _
      ((ringEquiv ψ w e h).lTensor M
        ((AlgebraTensorModule.cancelBaseChange R A A M (res φ E)).symm (x ⊗ₜ[R] y))) = _
  rw [AlgebraTensorModule.cancelBaseChange_symm_tmul,LinearEquiv.lTensor_tmul,ringEquiv_tmul,map_one]
  rfl
end Oka.Grauert.BaseTensor
