module

public import ANNS.ChapterIII.IntersectionWeightedImage
public import ANNS.ChapterIII.IntersectionPrime

/-! # ANNS III.2.142. Pulling a line back along an isomorphism of smooth compact curves -/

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

open IsLocalRing Cartier.Pullback Principal Modification

theorem curve_weight (h : IsComplexManifold R) (b : PureDim R 1) (D : Weil.Divisor R)
    (x : R.space) : weight D x = (CurveIndex.order h b D x).toNat := by
  by_cases hx : x ∈ Weil.support D
  · rw [weight,dite_eq_left hx,CurveIndex.order,point_eq h b x _ (Classical.choose_spec hx).2]
  rw [weight,dite_eq_right hx,not_ne_iff.mp (mt (order_ne h b D x).mp hx)]
  rfl

namespace Branch
variable (B : Branch R) (h : IsComplexManifold R) (b : PureDim R 1)
    (hf : Bijective B.toFun) (hg : ∀ y,Surjective (sharp B.map y))

include hg b in
theorem powers_on_curve {D : Weil.Divisor R} (hd : Weil.Effective D) :
    HasPowers h hd B.map (weight D ∘ B.toFun) := by
  intro y
  rw [curve_power h hd b,comp_apply,curve_weight h b,Ideal.map_pow,
    map_maximalIdeal_of_surjective _ (hg y)]
  rfl

include hf hg b in
theorem bijective_point (P : Weil.Component R) :
    B.degree (lineOf h (single P)) = 1 := by
  let hd := (single_reduced P).effective
  obtain ⟨I,hI,e⟩ := B.weighted_range h hd (B.powers_on_curve h b hg hd) hf.1.injOn
  obtain ⟨x,rfl⟩ := point_surj h b P
  have ht : I = {x} := by
    ext z
    rw [hI,hf.2.range_eq,univ_inter,single_support,Finset.mem_singleton]
    rfl
  rw [e,ht,Finset.sum_singleton,(single_reduced _).weight_eq (by rw [single_support];rfl)]
  rfl

theorem bijective_degree {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] {A : ComplexGeometry.Atlas X} (a : A.Pure 1)
    (B : Branch A.object) (hf : Bijective B.toFun) (hg : ∀ y,Surjective (sharp B.map y))
    (L : Picard.Classes A.object) : B.degree L = algebraicDegree a L := by
  let _ := carrierCompact (A:=A)
  have hi : Increments A.manifold B.degree := by
    intro M P
    rw [map_add,B.bijective_point A.manifold (A.pure_iff.mpr a) hf hg P]
  obtain ⟨D,rfl⟩ := onto_divisors a L
  rw [divisor_value,← sub_zero (B.degree _),← map_zero B.degree]
  exact difference hi D
end Branch

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection