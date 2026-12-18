module

public import Oka.BaseTensorRearrange

/-! Tensor comparison for the local rings gives the same comparison for any coefficient pullback. -/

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

variable {M N : Type} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
variable [AddCommGroup N] [Module S N] [Module B N] [IsScalarTower S B N]

def finish (S B E N : Type) [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup E] [Module S E] [AddCommGroup N] [Module S N] [Module B N] [IsScalarTower S B N] :
    (B ⊗[S] E) ⊗[B] N ≃+ E ⊗[S] N :=
  (TensorProduct.comm B _ N).toAddEquiv.trans
    ((AlgebraTensorModule.cancelBaseChange S B B N E).toAddEquiv.trans
      (TensorProduct.comm S N E).toAddEquiv)

theorem finish_tmul (y : E) (z : N) :
    finish S B E N (((1 : B) ⊗ₜ[S] y) ⊗ₜ[B] z) = y ⊗ₜ[S] z := by
  change TensorProduct.comm S N E ((AlgebraTensorModule.cancelBaseChange S B B N E)
    (z ⊗ₜ[B] ((1 : B) ⊗ₜ[S] y))) = _
  rw [AlgebraTensorModule.cancelBaseChange_tmul,one_smul]
  rfl

include e in
theorem on_modules (u : M →ₛₗ[ψ] N) (v : M →ₛₗ[φ] N) (a : ∀ x, u x = v x)
    (b : Function.Bijective (ChangeScalars.extend u))
    (h : Function.Bijective (compare w E)) :
    Function.Bijective (compare v E) := by
  let j := rearrange ψ w e M h
  let t := (AddEquiv.ofBijective _ (of_extension u b (B ⊗[S] E))).trans (finish S B E N)
  have l : ∀ z : res φ E ⊗[R] M, compare v E z = t (j z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
    | tmul y x =>
      unfold j
      rw [rearrange_tmul]
      change (show E from y) ⊗ₜ[S] v x =
        finish S B E N (((1 : B) ⊗ₜ[S] (show E from y)) ⊗ₜ[B] u x)
      rw [a,finish_tmul]
  rw [show ⇑(compare v E) = ⇑t ∘ ⇑j from funext l]
  exact t.bijective.comp j.bijective
end Oka.Grauert.BaseTensor
