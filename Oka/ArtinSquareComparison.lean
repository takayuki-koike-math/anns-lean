module

public import Oka.ArtinSquareTest

/-! The additive base tensor comparison of local rings is the underlying map of a ring homomorphism. -/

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
theorem compatible (r : R) :
    ψ (algebraMap R A r) = algebraMap S B (φ r) := by
  have h := w.map_smulₛₗ r 1
  rw [e,e,map_one,Algebra.smul_def,Algebra.smul_def,mul_one,mul_one] at h
  exact h

def comparison (φ : R →+* S) (ψ : A →+* B)
    (c : ∀ r, ψ (algebraMap R A r) = algebraMap S B (φ r)) :
    let _ := Algebra.compHom E φ
    E ⊗[R] A →+* E ⊗[S] B := by
  let _ := Algebra.compHom E φ
  exact mult ((right S E B).comp ψ) (algebraMap E (E ⊗[S] B))
    (fun r => by rw [RingHom.comp_apply, c, right_scalar]; rfl)

include e in
theorem comparison_eq (x : BaseTensor.res φ E ⊗[R] A) :
    comparison (E := E) φ ψ (compatible ψ w e) x = BaseTensor.compare w E x := by
  let _ := Algebra.compHom E φ
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul x y =>
    change algebraMap E (E ⊗[S] B) x * right S E B (ψ y) = (show E from x) ⊗ₜ[S] w y
    rw [product,e]
end Oka.Grauert.ArtinSquare
