module

public import Oka.BaseTensorArbitrary

/-! Linearity over the old total ring of the comparison with tensor factors reversed. -/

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

def flipped (E : Type) [AddCommGroup E] [Module S E] :
    A ⊗[R] res φ E →+ B ⊗[S] E :=
  (TensorProduct.comm S E B).toAddEquiv.toAddMonoidHom.comp
    ((compare w E).comp (TensorProduct.comm R A (res φ E)).toAddEquiv.toAddMonoidHom)

theorem flipped_tmul (a : A) (y : res φ E) :
    flipped w E (a ⊗ₜ[R] y) = w a ⊗ₜ[S] (show E from y) := rfl

include e in
theorem flipped_smul (a : A) (z : A ⊗[R] res φ E) :
    flipped w E (a • z) = ψ a • flipped w E z := by
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => rw [smul_add,map_add,hz,ht,map_add,smul_add]
  | tmul x y =>
    rw [TensorProduct.smul_tmul',flipped_tmul,flipped_tmul,TensorProduct.smul_tmul',
      smul_eq_mul,smul_eq_mul,e,e,map_mul]

def ringEquiv (e : ∀ a, w a = ψ a) (h : Function.Bijective (compare w E)) :
    A ⊗[R] res φ E ≃ₗ[A] res ψ (B ⊗[S] E) := by
  let _ := Module.compHom (B ⊗[S] E) ψ
  let t := ((TensorProduct.comm S E B).bijective.comp
    (h.comp (TensorProduct.comm R A (res φ E)).bijective))
  exact (AddEquiv.ofBijective (flipped w E) t).toLinearEquiv (flipped_smul ψ w e)

theorem ringEquiv_tmul (h : Function.Bijective (compare w E)) (a : A) (y : res φ E) :
    ringEquiv ψ w e h (a ⊗ₜ[R] y) =
      (show res ψ (B ⊗[S] E) from ψ a ⊗ₜ[S] (show E from y)) := by
  rw [← e]
  rfl
end Oka.Grauert.BaseTensor
