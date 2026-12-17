module

public import Oka.NullLift
public import Oka.Germ

/-! A quotient of a polynomial ring by a relation with monic leading term is integral over the image of its coefficients. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Polynomial
variable {A B : Type} [CommRing A] [CommRing B]

theorem integral_range (e : A[X] →+* B) (he : Function.Surjective e)
    (P : A[X]) (hm : P.Monic) (h : e P = 0) :
    Algebra.IsIntegral (e.comp C).range B := by
  let a := e.comp C
  have hi : IsIntegral a.range (e X) := by
    refine ⟨P.map a.rangeRestrict,hm.map _,?_⟩
    rw [eval₂_map]
    change P.eval₂ (e.comp C) (e X) = 0
    rw [← hom_eval₂,eval₂_C_X,h]
  constructor
  intro z
  obtain ⟨q,rfl⟩ := he z
  induction q using Polynomial.induction_on' with
  | add p q u v =>
    rw [map_add]
    exact u.add v
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    exact IsIntegral.mul (isIntegral_algebraMap (R := a.range) (x := a.rangeRestrict r)) (hi.pow n)
end Oka.Nullstellensatz
