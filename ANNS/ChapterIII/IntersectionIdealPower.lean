module

public import ANNS.ChapterIII.CurveOrders
public import ANNS.ChapterIII.CurvePointClass
public import ANNS.ChapterIII.IdealDivisorCorrespondence

/-! # ANNS III.2.143. The defining ideal of a divisor at a point on only one component -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open IsLocalRing AnalyticGeometry.Codimension Principal
variable {x : R.space}

open Cartier Cartier.Twist
variable (h : IsComplexManifold R) {D : Weil.Divisor R} (hd : Weil.Effective D)

include hd in
theorem effective : Cartier.Effective (ofWeil h D) := by
  apply (effective_compare h _).mpr
  rw [toWeil_ofWeil]
  exact hd

def idealOf (h : IsComplexManifold R) {D : Weil.Divisor R} (hd : Weil.Effective D) :=
  ideal (effective h hd)

theorem ideal_support_eq : (idealOf h hd).support = Weil.support D := by
  rw [idealOf,support_weil h,toWeil_ofWeil]

theorem ideal_formula : (idealOf h hd).atPoint x = Ideal.span {product h D x} := by
  have hs : ∀ (E : Cartier.Divisor R), E = ofFamily (regular_of_ne h (product_ne h D)) →
      ∀ he : Cartier.Effective E, (ideal he).atPoint x = Ideal.span {product h D x} := by
    rintro _ rfl _
    exact Resolution.span_family _ x
  exact hs _ (ofWeil_effective h hd) _

theorem sole_power (P : Weil.Component R) (hp : x ∈ P.val)
    (hu : ∀ Q : Weil.Component R, D.val Q ≠ 0 → x ∈ Q.val → Q = P) :
    (idealOf h hd).atPoint x = (vanishing R P.val).atPoint x ^ (D.val P).toNat := by
  rw [ideal_formula,equation_span h P x,Ideal.span_singleton_pow,product]
  by_cases hn : D.val P = 0
  · have hm : Principal.active D x = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro Q hq
      obtain ⟨hc,hx⟩ := Principal.mem_active.mp hq
      exact hc (by rw [hu Q hc hx,hn])
    rw [hm,Finset.prod_empty,hn,Int.toNat_zero,pow_zero]
  have he : Principal.active D x = {P} := by
    ext Q
    rw [Principal.mem_active,Finset.mem_singleton]
    exact ⟨fun q => hu Q q.1 q.2,fun q => q.symm ▸ (show D.val P ≠ 0 ∧ x ∈ P.val from ⟨hn,hp⟩)⟩
  rw [he,Finset.prod_singleton]

theorem curve_power (b : PureDim R 1) (x : R.space) :
    (idealOf h hd).atPoint x = maximalIdeal (LocalRing R x) ^ (CurveIndex.order h b D x).toNat := by
  have e : (vanishing R (point h b x).val).atPoint x = maximalIdeal (LocalRing R x) :=
    Dimension.point_ideal x
  exact (sole_power h hd (point h b x) rfl fun Q _ hx => (point_eq h b x Q hx).symm).trans
    (congrArg (· ^ (CurveIndex.order h b D x).toNat) e)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection