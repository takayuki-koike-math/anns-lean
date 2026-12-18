module

public import Oka.ArtinSquareTest

/-! Surjectivity prevents distinct lifts to a ring over the chosen coefficient algebra. -/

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
theorem rigidity (f : Function.Surjective (BaseTensor.compare w E))
    (i j : B →+* C) (q : E →+* C)
    (a : ∀ x, i (ψ x) = j (ψ x))
    (b : ∀ y, i (algebraMap S B y) = q (algebraMap S E y))
    (c : ∀ y, j (algebraMap S B y) = q (algebraMap S E y)) : i = j := by
  have eq (x : BaseTensor.res φ E ⊗[R] A) :
      mult i q b (BaseTensor.compare w E x) = mult j q c (BaseTensor.compare w E x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul x y =>
      change mult i q b ((show E from x) ⊗ₜ[S] w y) = mult j q c ((show E from x) ⊗ₜ[S] w y)
      rw [mult_tmul,mult_tmul,e,a]
  ext y
  obtain ⟨x,hx⟩ := f ((1 : E) ⊗ₜ[S] y)
  have m := eq x
  rw [hx,mult_tmul,mult_tmul,map_one,one_mul,one_mul] at m
  exact m
end Oka.Grauert.ArtinSquare
