module

public import Oka.PerfectModel

/-! Change the local ring by a ring isomorphism. These operations keep the indices and commute with passage to the residue field. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence
variable {R : Type} [CommRing R] {I J K L : Type}
variable {S : Type} [CommRing S] {C : Cochains R} {E : Cochains S} {j : ℕ}
variable {φ : R ≃+* S}

def sendRow (φ : R →+* S) (a : I → R) : I → S := fun i => φ (a i)

theorem send_smul (φ : R →+* S) (t : R) (a : I → R) :
    sendRow φ (t • a) = φ t • sendRow φ a :=
  funext fun i => map_mul φ t (a i)

theorem send_sub (φ : R →+* S) (x y : I → R) :
    sendRow φ (x-y) = sendRow φ x - sendRow φ y :=
  funext fun i => map_sub φ (x i) (y i)

theorem send_add (φ : R →+* S) (x y : I → R) :
    sendRow φ (x+y) = sendRow φ x + sendRow φ y :=
  funext fun i => map_add φ (x i) (y i)

theorem send_zero (φ : R →+* S) :
    sendRow φ (0 : I → R) = 0 := funext fun _ => map_zero φ

theorem send_inv (φ : R ≃+* S) (x : I → R) :
    sendRow φ.symm.toRingHom (sendRow φ.toRingHom x) = x :=
  funext fun _ => φ.symm_apply_apply _

theorem send_onto (φ : R →+* S) (s : Function.Surjective φ) :
    Function.Surjective (sendRow φ : (I → R) → I → S) := by
  intro x
  choose y hy using fun i => s (x i)
  exact ⟨y,funext hy⟩

theorem send_ideal {φ : R →+* S} {P : Ideal S} {x : I → R} :
    Inside P (sendRow φ x) ↔ Inside (P.comap φ) x := Iff.rfl

def transport (φ : R ≃+* S) (A : (I → R) →ₗ[R] (J → R)) :
    (I → S) →ₗ[S] (J → S) where
  toFun a := sendRow φ.toRingHom (A (sendRow φ.symm.toRingHom a))
  map_add' := by
    intro a b
    rw [send_add,map_add,send_add]
  map_smul' := by
    intro r a
    rw [send_smul,map_smul,send_smul]
    simp

theorem transport_send (φ : R ≃+* S) (A : (I → R) →ₗ[R] (J → R)) (a : I → R) :
    transport φ A (sendRow φ.toRingHom a) = sendRow φ.toRingHom (A a) := by
  change sendRow φ.toRingHom (A (sendRow φ.symm.toRingHom (sendRow φ.toRingHom a))) = _
  rw [send_inv]
end Oka.Grauert.Perfect
