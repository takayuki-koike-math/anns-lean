module

public import ANNS.ChapterIII.CompactDivisorSum
public import ANNS.ChapterIII.DivisorBundle
public import ANNS.ChapterIII.WeilCartier
public import ANNS.ChapterIII.PicardExactSequence

/-! # ANNS III.2, (197). The class of a Weil divisor and its total order as additive maps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Weil Principal

def lineOf (h : IsComplexManifold R) : Weil.Divisor R →+ Picard.Classes R where
  toFun D := Cartier.Twist.pic (Cartier.ofWeil h D)
  map_zero' := by
    have he : Cartier.ofWeil h 0 = 1 := (Cartier.weilEquiv h).symm.map_one
    rw [he,Cartier.Twist.pic_one]
  map_add' D E := by
    have he : Cartier.ofWeil h (D+E) = Cartier.ofWeil h D * Cartier.ofWeil h E :=
      (Cartier.weilEquiv h).symm.map_mul (Multiplicative.ofAdd D) (Multiplicative.ofAdd E)
    rw [he,Cartier.Twist.pic_mul]

theorem lineOf_bundle {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] (A : Atlas X) (D : Weil.Divisor A.object) :
    lineOf A.manifold D =
      HolBundle.Line.cl (Cartier.Twist.bundle A (Cartier.ofWeil A.manifold D)) :=
  (Cartier.Twist.bundle_class _).symm

theorem lineOf_sum (h : IsComplexManifold R) (D : Weil.Divisor R) (hD : IsCompact (support D)) :
    lineOf h D = ∑ P ∈ active D hD,D.val P • lineOf h (single P) := by
  conv_lhs => rw [decomposition D hD]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_zsmul _ _ _

variable [CompactSpace R.space]

def points (D : Weil.Divisor R) : Finset (Component R) := active D (support_closed D).isCompact

theorem mem_points (D : Weil.Divisor R) (P : Component R) :
    P ∈ points D ↔ D.val P ≠ 0 := mem_active _ _ P

def mass (R : LocRingSpC) [CompactSpace R.space] : Weil.Divisor R →+ ℤ where
  toFun D := totalOrder D (support_closed D).isCompact
  map_zero' := by
    apply Finset.sum_eq_zero
    exact fun _ _ => rfl
  map_add' D E := by
    let s := points D ∪ points E
    have d : ∀ P,D.val P ≠ 0 → P ∈ s :=
      fun P hP => Finset.mem_union_left _ ((mem_points _ _).mpr hP)
    have e : ∀ P,E.val P ≠ 0 → P ∈ s :=
      fun P hP => Finset.mem_union_right _ ((mem_points _ _).mpr hP)
    have de : ∀ P,(D+E).val P ≠ 0 → P ∈ s := by
      intro P hp
      by_cases hd : D.val P = 0
      · exact e P fun he => hp (show D.val P + E.val P = 0 by rw [hd,he,zero_add])
      exact d P hd
    rw [total_on _ _ s de,total_on _ _ s d,total_on _ _ s e,← Finset.sum_add_distrib]
    rfl

theorem mass_single (P : Component R) : mass R (single P) = 1 := by
  change totalOrder _ _ = _
  rw [total_on _ _ {P} (fun Q hq => by
    by_contra hn
    exact hq (ite_eq_right (mt Finset.mem_singleton.mpr hn))),Finset.sum_singleton,
    single_apply,ite_eq_left rfl]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex