module

public import Oka.ArtinSquareComparison

/-! Invert the finite comparison to extend maps to any commutative ring for which the base factors through the chosen coefficient algebra. -/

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

include e in
theorem comparison_bijective (f : Function.Bijective (BaseTensor.compare w E)) :
    Function.Bijective (comparison (E := E) φ ψ (compatible ψ w e)) := by
  let _ := Algebra.compHom E φ
  have q : ⇑(comparison (E := E) φ ψ (compatible ψ w e)) = ⇑(BaseTensor.compare w E) :=
    funext (comparison_eq ψ w e)
  rw [q]
  exact f

include e in
theorem extension (f : Function.Bijective (BaseTensor.compare w E)) (i : A →+* C)
    (j : E →+* C)
    (t : ∀ r, i (algebraMap R A r) = j (algebraMap S E (φ r))) :
    ∃ k : B →+* C, (∀ a, k (ψ a) = i a) ∧
      ∀ s, k (algebraMap S B s) = j (algebraMap S E s) := by
  let _ := Algebra.compHom E φ
  let a := comparison (E := E) φ ψ (compatible ψ w e)
  let u := RingEquiv.ofBijective a (comparison_bijective ψ w e f)
  let v : E ⊗[R] A →+* C := mult i j t
  let k := (v.comp u.symm.toRingHom).comp (right S E B)
  have eq (x : E ⊗[R] A) (b : B) (h : a x = right S E B b) : k b = v x := by
    change v (u.symm (right S E B b)) = v x
    rw [← h]
    exact congrArg v (u.symm_apply_apply x)
  refine ⟨k,fun x => ?_,fun s => ?_⟩
  · rw [eq ((1 : E) ⊗ₜ[R] x) (ψ x) (by
      change algebraMap E (E ⊗[S] B) 1 * right S E B (ψ x) = _
      rw [map_one,one_mul])]
    change j 1 * i x = i x
    rw [map_one,one_mul]
  · rw [eq ((algebraMap S E s) ⊗ₜ[R] (1 : A)) (algebraMap S B s) (by
      change algebraMap E (E ⊗[S] B) _ * right S E B (ψ 1) = _
      rw [map_one,map_one,mul_one,right_scalar]
      rfl)]
    change j (algebraMap S E s) * i 1 = _
    rw [map_one,mul_one]
end Oka.Grauert.ArtinSquare
