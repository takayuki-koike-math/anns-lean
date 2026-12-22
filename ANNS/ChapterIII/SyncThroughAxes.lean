module

public import ANNS.ChapterIII.SyncCoordinateRadical

/-! # ANNS III.2.71–72. Discarding the axes missing a point, with all multiplicities retained -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
open ANNS.ChapterII.SheafModules LocalCoordinates Principal Fractions Twist
open ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open scoped nonZeroDivisors
variable {A : DefiningIdeal R} {x : R.space} {n : ℕ} {D : Opens (H n)}

namespace ReducedExceptional

/-- The axes passing through q in the chart with centre p. -/
def through (p q : D) (s : Finset (Fin n)) : Finset (Fin n) :=
  s.filter fun i => q.val i = p.val i

theorem through_iff {p q : D} {s : Finset (Fin n)} {i : Fin n} :
    i ∈ through p q s ↔ i ∈ s ∧ q.val i = p.val i :=
  Finset.mem_filter

theorem through_self (p : D) (s : Finset (Fin n)) : through p p s = s := by
  ext i
  exact through_iff.trans ⟨And.left,fun h => ⟨h,rfl⟩⟩

theorem inactive_unit (p q : D) (d : Fin n → ℕ)
    (s : Finset (Fin n)) (h : ∀ i ∈ s, q.val i ≠ p.val i) :
    IsUnit (∏ i ∈ s, axis p q i ^ d i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnit_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact ((axis_unit p q i (h i (Finset.mem_insert_self _ _))).pow _).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem recenter (p q : D) (s : Finset (Fin n)) (d : Fin n → ℕ) :
    Associated (∏ i ∈ s, axis p q i ^ d i)
      (∏ i ∈ through p q s, parameter q i ^ d i) := by
  have w : (∏ i ∈ through p q s, axis p q i ^ d i) =
      ∏ i ∈ through p q s, parameter q i ^ d i :=
    Finset.prod_congr rfl fun i hi => congrArg (· ^ d i) (axis_eq p q i (through_iff.mp hi).2)
  rw [← w,← Finset.prod_filter_mul_prod_filter_not s (fun i => q.val i = p.val i)
    (fun i => axis p q i ^ d i)]
  exact (associated_mul_unit_right _ _ (inactive_unit p q d _
    (fun _ h => (Finset.mem_filter.mp h).2))).symm

theorem exponent_at (p q : D) (s : Finset (Fin n)) (d : Fin n → ℕ)
    (i : Fin n) (h : i ∈ through p q s) :
    emultiplicity (parameter q i) (∏ j ∈ s, axis p q j ^ d j) = ↑(d i) := by
  have := ((corollary_2_5 (example_2_3_domain D)).2 q).2.1
  exact (emult_associated _ (recenter p q s d)).trans
    (Crossings.exponent_product (Crossings.prime q) (Crossings.distinct q) _ d i h)

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
