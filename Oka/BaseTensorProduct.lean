module

public import Oka.BaseTensorFinite
public import Oka.FibreTensorCopies

/-! A tensor comparison on a finite product is bijective if it is so at every corresponding component. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable {φ : R →+* S} (v : M →ₛₗ[φ] N)
open scoped TensorProduct
variable {I J : Type} [Finite I] [Finite J] {P : I → Type} {Q : J → Type}
variable [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable [∀ j, AddCommGroup (Q j)] [∀ j, Module S (Q j)]

theorem compare_product (e : J ≃ I) (l : M ≃ₗ[R] (∀ i, P i)) (r : N ≃ₗ[S] (∀ j, Q j))
    (w : ∀ j, P (e j) →ₛₗ[φ] Q j) (c : ∀ x j, r (v x) j = w j (l x (e j)))
    (E : Type) [AddCommGroup E] [Module S E]
    (a : ∀ j, Function.Bijective (compare (w j) E)) :
    Function.Bijective (compare v E) := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  let l' := ((l.lTensor (res φ E)).trans (TensorProduct.piRight R R (res φ E) P)).trans
    (LinearEquiv.piCongrLeft' R (fun i => res φ E ⊗[R] P i) e.symm)
  let r' := (r.lTensor E).trans (TensorProduct.piRight S S E Q)
  let d := AddEquiv.piCongrRight fun j => AddEquiv.ofBijective _ (a j)
  let b := (l'.toAddEquiv.trans d).trans r'.symm.toAddEquiv
  suffices h : ∀ x, compare v E x = b x from (funext h).symm ▸ b.bijective
  intro z
  apply r'.injective
  change r' (compare v E z) = r' (r'.symm (d (l' z)))
  rw [LinearEquiv.apply_symm_apply]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul y x =>
    funext j
    change (show E from y) ⊗ₜ[S] r (v x) j = (show E from y) ⊗ₜ[S] w j (l x (e j))
    rw [c]
end Oka.Grauert.BaseTensor
