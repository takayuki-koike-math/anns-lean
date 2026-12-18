module

public import Oka.ArtinSquareLocal

/-! Locality for quotients of the tensor with an infinitesimal residue extension. -/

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

variable [Algebra R A] [Algebra R E]

def right (R A E : Type) [CommRing R] [CommRing A] [CommRing E] [Algebra R A] [Algebra R E] :
    E →+* A ⊗[R] E :=
  (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := E)).toRingHom

theorem left_apply (a : A) : algebraMap A (A ⊗[R] E) a = a ⊗ₜ[R] (1 : E) := rfl

theorem right_apply (y : E) : right R A E y = (1 : A) ⊗ₜ[R] y := rfl

theorem right_scalar (r : R) :
    right R A E (algebraMap R E r) = algebraMap A (A ⊗[R] E) (algebraMap R A r) :=
  (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := A) (B := E) r).symm

theorem product (a : A) (y : E) :
    algebraMap A (A ⊗[R] E) a * right R A E y = a ⊗ₜ[R] y := by
  rw [left_apply,right_apply,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem nil_image (t : ∀ y : E, ∃ r, IsNilpotent (y - algebraMap R E r))
    (z : A ⊗[R] E) :
    ∃ a : A, z - algebraMap A (A ⊗[R] E) a ∈ nilradical (A ⊗[R] E) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    obtain ⟨a,ha⟩ := hz
    obtain ⟨b,hb⟩ := hz'
    exact ⟨a+b,by rw [map_add,add_sub_add_comm]; exact Ideal.add_mem _ ha hb⟩
  | tmul a y =>
    obtain ⟨r,hr⟩ := t y
    refine ⟨a * algebraMap R A r,?_⟩
    have e := mem_nilradical.mpr (hr.map (right R A E))
    rw [map_sub,right_scalar] at e
    rw [← product,map_mul,← mul_sub]
    exact Ideal.mul_mem_left _ _ e

theorem local_tensor [IsLocalRing A] [Nontrivial C]
    (t : ∀ y : E, ∃ r, IsNilpotent (y - algebraMap R E r))
    (q : A ⊗[R] E →+* C) (s : Function.Surjective q) : IsLocalRing C := by
  apply local_of_nil (q.comp (algebraMap A _))
  intro c
  obtain ⟨z,rfl⟩ := s c
  obtain ⟨a,ha⟩ := nil_image t z
  refine ⟨a,?_⟩
  rw [RingHom.comp_apply,← map_sub]
  exact mem_nilradical.mpr ((mem_nilradical.mp ha).map q)
end Oka.Grauert.ArtinSquare
