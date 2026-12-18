module

public import ANNS.ChapterIII.CartierProducts

/-! # ANNS III.2.67. Independence of the quotient and the map from Cartier to Weil divisors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

open Principal Along

variable {P B : Pair R} {D E : Divisor R}

def Pair.weil (P : Pair R) (h : IsComplexManifold R) : Weil.Divisor R :=
  zeroDivisor h (ne_of_regular P.regNum) - zeroDivisor h (ne_of_regular P.regDen)

theorem Pair.compare (P B : Pair R) (h : IsComplexManifold R) :
    P.divisor = B.divisor ↔ P.weil h = B.weil h := by
  rw [Pair.same,Pair.weil,Pair.weil,sub_eq_sub_iff_add_eq_add,
    ← zeroDivisor_mul,← zeroDivisor_mul,← associated_iff]
  rfl

theorem Pair.weil_mul (P B : Pair R) (h : IsComplexManifold R) :
    (P.mul B).weil h = P.weil h + B.weil h := by
  change zeroDivisor h (mul_ne h (ne_of_regular P.regNum) (ne_of_regular B.regNum)) -
    zeroDivisor h (mul_ne h (ne_of_regular P.regDen) (ne_of_regular B.regDen)) = _
  rw [zeroDivisor_mul h (ne_of_regular P.regNum) (ne_of_regular B.regNum),
    zeroDivisor_mul h (ne_of_regular P.regDen) (ne_of_regular B.regDen),Pair.weil,Pair.weil]
  abel

def toWeil (h : IsComplexManifold R) (D : Divisor R) : Weil.Divisor R :=
  (decompose h D).choose.weil h

theorem Pair.Presents.toWeil_eq (h : IsComplexManifold R) (hp : P.Presents D) :
    toWeil h D = P.weil h :=
  ((decompose h D).choose.compare P h).mp
    ((Pair.presents_iff.mp (decompose h D).choose_spec.1).trans (Pair.presents_iff.mp hp).symm)

theorem toWeil_injective (h : IsComplexManifold R) : Function.Injective (toWeil h) := by
  intro D E he
  obtain ⟨P,hp,_⟩ := decompose h D
  obtain ⟨B,hb,_⟩ := decompose h E
  rw [hp.toWeil_eq h,hb.toWeil_eq h] at he
  exact (Pair.presents_iff.mp hp).symm.trans
    (((P.compare B h).mpr he).trans (Pair.presents_iff.mp hb))

theorem toWeil_mul (h : IsComplexManifold R) (D E : Divisor R) :
    toWeil h (D*E) = toWeil h D + toWeil h E := by
  obtain ⟨P,hp,_⟩ := decompose h D
  obtain ⟨B,hb,_⟩ := decompose h E
  rw [(hp.mul hb).toWeil_eq h,hp.toWeil_eq h,hb.toWeil_eq h,Pair.weil_mul]

theorem toWeil_one (h : IsComplexManifold R) : toWeil h 1 = 0 := by
  have e := toWeil_mul h 1 1
  rw [one_mul] at e
  exact (add_left_cancel (e.symm.trans (add_zero _).symm))

theorem toWeil_inv (h : IsComplexManifold R) (D : Divisor R) :
    toWeil h D⁻¹ = -toWeil h D := by
  apply eq_neg_of_add_eq_zero_left
  rw [← toWeil_mul,inv_mul_cancel,toWeil_one]

theorem toWeil_div (h : IsComplexManifold R) (D E : Divisor R) :
    toWeil h (D/E) = toWeil h D - toWeil h E := by
  rw [div_eq_mul_inv,toWeil_mul,toWeil_inv,sub_eq_add_neg]

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
