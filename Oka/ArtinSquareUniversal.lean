module

public import Oka.ArtinSquareClosed
public import Oka.BaseTensorArbitrary

/-! The ordinary pushout criterion is equivalent to bijectivity of the algebraic tensor product comparison. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ArtinSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S A B E C : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [CommRing E] [CommRing C]
open scoped TensorProduct
variable [Algebra R A] [Algebra S B] [Algebra S E]
variable {φ : R →+* S} (ψ : A →+* B)
variable (w : A →ₛₗ[φ] B) (e : ∀ a, w a = ψ a)

/-- The universal property in commutative rings. No locality, finiteness or reducedness. -/
def Universal (φ : R →+* S) (ψ : A →+* B) : Prop :=
  ∀ (C : Type) [CommRing C] (i : A →+* C) (j : S →+* C),
    (∀ r, i (algebraMap R A r) = j (φ r)) →
      ∃! k : B →+* C, (∀ a, k (ψ a) = i a) ∧ ∀ s, k (algebraMap S B s) = j s

include e in
theorem universal_closed (c : Closed φ ψ) : Universal φ ψ :=
  fun _ _ i j t => closed_lifts ψ w e c i j t

theorem Universal.artin (c : Universal φ ψ) : UniqueLifts φ ψ :=
  fun _ _ _ _ i j _ t => c _ i j t

include e in
theorem universal_of_tensor (f : Function.Bijective (ChangeScalars.extend w)) :
    Universal φ ψ := by
  intro C _ i j t
  have g := BaseTensor.of_extension w f S
  obtain ⟨k,hk,hj⟩ := extension ψ w e g i j t
  refine ⟨k,⟨hk,hj⟩,?_⟩
  rintro u ⟨a,b⟩
  exact rigidity ψ w e g.2 u k j (fun x => (a x).trans (hk x).symm) b hj

include e in
theorem tensor_of_universal (c : Universal φ ψ) :
    Function.Bijective (ChangeScalars.extend w) := by
  let _ := φ.toAlgebra
  let m : S ⊗[R] A →+* B := mult ψ (algebraMap S B) (compatible ψ w e)
  have eq : ⇑(ChangeScalars.extend w) = ⇑m := by
    ext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul s a =>
      rw [ChangeScalars.on_tmul,e,Algebra.smul_def]
      rfl
  obtain ⟨k,⟨hk,hj⟩,_⟩ := c _ (right R S A) (algebraMap S (S ⊗[R] A))
    (fun r => right_scalar r)
  have es : m.comp k = RingHom.id B := by
    apply (c _ ψ (algebraMap S B) (compatible ψ w e)).unique _ ⟨fun _ => rfl,fun _ => rfl⟩
    constructor
    · intro a
      rw [RingHom.comp_apply,hk]
      change algebraMap S B 1 * ψ a = ψ a
      rw [map_one,one_mul]
    · intro s
      rw [RingHom.comp_apply,hj]
      change algebraMap S B s * ψ 1 = _
      rw [map_one,mul_one]
  rw [eq]
  refine Function.bijective_iff_has_inverse.mpr ⟨k,?_,fun b => DFunLike.congr_fun es b⟩
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul s a =>
    change k (algebraMap S B s * ψ a) = s ⊗ₜ[R] a
    rw [map_mul,hk,hj,product]

include e in
theorem universal_iff : Universal φ ψ ↔ Function.Bijective (ChangeScalars.extend w) :=
  ⟨tensor_of_universal ψ w e,universal_of_tensor ψ w e⟩
end Oka.Grauert.ArtinSquare
