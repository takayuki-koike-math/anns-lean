module

public import Oka.ArtinSquareUniversal

/-! If the base is a quotient, a pushout is exactly the quotient by the extended ideal. -/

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

variable (s : Function.Surjective φ)

include s in
theorem universal_ker (c : Universal φ ψ) :
    RingHom.ker ψ ≤ Ideal.map (algebraMap R A) (RingHom.ker φ) := by
  let I := Ideal.map (algebraMap R A) (RingHom.ker φ)
  let i := Ideal.Quotient.mk I
  have a : RingHom.ker φ ≤ RingHom.ker (i.comp (algebraMap R A)) := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap R A) hx)
  obtain ⟨j,hj⟩ := descend φ s _ a
  obtain ⟨k,⟨hk,_⟩,_⟩ := c _ i j (fun x => (hj x).symm)
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change i x = 0
  rw [← hk,show ψ x = 0 from hx,map_zero]

include e s in
theorem universal_surjective (c : Universal φ ψ) : Function.Surjective ψ := by
  let _ := φ.toAlgebra
  intro b
  obtain ⟨z,rfl⟩ := (tensor_of_universal ψ w e c).2 b
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨x',hx'⟩ := hx
    obtain ⟨y',hy'⟩ := hy
    exact ⟨x' + y',by rw [map_add,map_add,hx',hy']⟩
  | tmul t a =>
    obtain ⟨r,rfl⟩ := s t
    refine ⟨r • a,?_⟩
    rw [← e,ChangeScalars.on_tmul,w.map_smulₛₗ]

include e s in
theorem closed_iff : Closed φ ψ ↔ Universal φ ψ :=
  ⟨universal_closed ψ w e,fun c => ⟨s,universal_surjective ψ w e s c,universal_ker ψ s c⟩⟩

include e in
theorem universal_tensors (c : Universal φ ψ) (U : Type) [AddCommGroup U] [Module S U] :
    Function.Bijective (BaseTensor.compare w U) :=
  BaseTensor.of_extension w (tensor_of_universal ψ w e c) U
end Oka.Grauert.ArtinSquare
