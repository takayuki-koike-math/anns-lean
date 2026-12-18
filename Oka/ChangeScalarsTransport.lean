module

public import Oka.ChangeScalarsSquare

/-! Transport scalar extension across a semilinearly commuting square of linear equivalences. -/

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

variable (w : P →ₛₗ[φ] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[S] Q)
variable (e : ∀ x, b (v x) = w (a x))

include e

theorem transport :
    let _ := φ.toAlgebra
    ∀ z : S ⊗[R] M, b (extend v z) = extend w (LinearEquiv.baseChange R S M P a z) := by
  let _ := φ.toAlgebra
  intro _ z
  induction z using TensorProduct.inductionOn with
  | tmul s x => rw [LinearEquiv.baseChange_tmul,on_tmul,on_tmul,map_smul,e]
  | add z t hz ht => rw [map_add,map_add,map_add,map_add,hz,ht]

theorem surjective_iff :
    let _ := φ.toAlgebra
    Function.Surjective (extend v) ↔ Function.Surjective (extend w) := by
  let _ := φ.toAlgebra
  let f := LinearEquiv.baseChange R S M P a
  constructor
  · intro hv y
    obtain ⟨x,rfl⟩ := (b.surjective.comp hv) y
    exact ⟨f x,(transport v w a b e x).symm⟩
  · intro hw y
    obtain ⟨x,hx⟩ := (hw.comp f.surjective) (b y)
    exact ⟨x,b.injective ((transport v w a b e x).trans hx)⟩

theorem bijective_iff :
    let _ := φ.toAlgebra
    Function.Bijective (extend v) ↔ Function.Bijective (extend w) := by
  let _ := φ.toAlgebra
  let f := LinearEquiv.baseChange R S M P a
  apply and_congr _ (surjective_iff v w a b e)
  constructor
  · intro hv x y h
    obtain ⟨x,rfl⟩ := f.surjective x
    obtain ⟨y,rfl⟩ := f.surjective y
    exact congrArg f (hv (b.injective ((transport v w a b e x).trans
      (h.trans (transport v w a b e y).symm))))
  · intro hw x y h
    exact f.injective (hw ((transport v w a b e x).symm.trans
      ((congrArg b h).trans (transport v w a b e y))))
end Oka.Grauert.ChangeScalars
