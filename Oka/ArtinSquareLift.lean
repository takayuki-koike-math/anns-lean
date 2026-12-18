module

public import Oka.ArtinSquareLevels

/-! A test-ring lift detects the image of every element in the kernel of the ring comparison. -/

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

/-- Existence, without uniqueness, of compatible lifts to every local Artin test ring. -/
def Lifts (φ : R →+* S) (ψ : A →+* B) :=
  ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C]
    (i : A →+* C) (j : S →+* C), IsLocalHom i → IsLocalHom j →
    (∀ r, i (algebraMap R A r) = j (φ r)) →
      ∃ k : B →+* C, (∀ a, k (ψ a) = i a) ∧ ∀ s, k (algebraMap S B s) = j s

def mult (k : B →+* C) (l : E →+* C)
    (t : ∀ s, k (algebraMap S B s) = l (algebraMap S E s)) :
    E ⊗[S] B →+* C := by
  let _ := (l.comp (algebraMap S E)).toAlgebra
  let a : E →ₐ[S] C := { l with commutes' := fun _ => rfl }
  let b : B →ₐ[S] C := { k with commutes' := t }
  exact (Algebra.TensorProduct.lift a b (fun x y => mul_comm _ _)).toRingHom

theorem mult_tmul (k : B →+* C) (l : E →+* C)
    (t : ∀ s, k (algebraMap S B s) = l (algebraMap S E s)) (y : E) (b : B) :
    mult k l t (y ⊗ₜ[S] b) = l y * k b := rfl

include e in
theorem detect (z : BaseTensor.res φ E ⊗[R] A) (hz : BaseTensor.compare w E z = 0) :
    let _ := Algebra.compHom E φ
    ∀ (q : A ⊗[R] E →+* C) (k : B →+* C),
    (∀ a, k (ψ a) = q (algebraMap A (A ⊗[R] E) a)) →
    (∀ s, k (algebraMap S B s) = q (right R A E (algebraMap S E s))) →
      q (TensorProduct.comm R (BaseTensor.res φ E) A z) = 0 := by
  let _ := Algebra.compHom E φ
  intro _ q k a b
  let l := q.comp (right R A E)
  have eq : ∀ z : BaseTensor.res φ E ⊗[R] A,
      q (TensorProduct.comm R (BaseTensor.res φ E) A z) =
        mult k l b (BaseTensor.compare w E z) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul y r =>
      change q (r ⊗ₜ[R] (show E from y)) = mult k l b ((show E from y) ⊗ₜ[S] w r)
      rw [mult_tmul,e,a,← product,map_mul,mul_comm]
      rfl
  rw [eq,hz,map_zero]
end Oka.Grauert.ArtinSquare
