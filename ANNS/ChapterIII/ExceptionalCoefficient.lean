module

public import ANNS.ChapterIII.ReflectOrder
public import ANNS.ChapterIII.StrictComposition

/-! # ANNS III.2.70. The exceptional coefficient and the equation at the center. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable {h : IsComplexManifold R} {k : IsComplexManifold T}

open ANNS.ChapterIII.VanishingOrder IsLocalRing Twist Along
open scoped ENat

variable {E : Set T.space} {I : DefiningIdeal R} {L : Cartier.Divisor R} {F : Cartier.Divisor T}

open Principal LocalEquation Fractions

theorem Reflects.coeff (g : IsComplexManifold T) (P : Weil.Component T)
    (a : Reflects φ P.val x) (he : Exceptional φ {x} P)
    (H : IsPull φ L F) (hL : Effective L) :
    (toWeil g F).val P = ((pointOrder ((zeroFamily hL).germ x)).toNat : ℤ) := by
  rw [← zero_weil g (H.effective hL)]
  change ((exponent P.val (zeroFamily (H.effective hL))).toNat : ℤ) = _
  rw [a.order he H hL]

theorem order_equation (hL : Effective L) {a : Sections R.space U}
    (ha : Regular R a) (hd : Defines L (liftUnit ha)) (hx : x ∈ U) :
    pointOrder ((zeroFamily hL).germ x) = pointOrder (germAt R hx a) := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro j
  rw [point_le,ideal_equation hL ha hd ⟨x,hx⟩,Ideal.span_singleton_le_iff_mem,le_pointOrder]

theorem strict_add (h : IsComplexManifold R) (g : IsComplexManifold T)
    (f : Over φ {x}) (P : Weil.Component T) (he : P.val = φ.val.base ⁻¹' {x})
    (D : Weil.Divisor R) :
    transform h g (f.full g) D = strictDivisor h g f D +
      (transform h g (f.full g) D).val P • single P := by
  apply Weil.ext
  intro Q
  let W := transform h g (f.full g) D
  change W.val Q = (strictDivisor h g f D).val Q + W.val P • (single P).val Q
  rw [strict_coeff,single_apply,zsmul_eq_mul,Int.cast_id]
  by_cases e : Q = P
  · subst Q
    rw [ite_eq_left (show Exceptional φ {x} P from he.le),ite_eq_left rfl,zero_add,mul_one]
  have hn : ¬ Exceptional φ {x} Q := fun hx ↦ e (prime_eq g (hx.trans he.ge))
  rw [ite_eq_right hn,ite_eq_right e,mul_zero,add_zero]

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
