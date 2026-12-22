module

public import ANNS.ChapterIII.SyncSingularMultiplicity

/-! # ANNS III.2.71–72. Testing a bound in all adapted charts above a point -/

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
open ANNS.ChapterIII.Coherence OpenRestriction Crossings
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
variable {F : DefiningIdeal T} {m : ℕ}

open ReducedExceptional

namespace ResolvedFamily

variable (v : ResolvedFamily π)

theorem max_in_charts (x : R.space) (m : ℕ) :
    v.maxMultiplicity x ≤ m ↔
      ∀ y : T.space, π.val.base y = x →
        ∀ c : Coordinates (extendIdeal π (singularIdeal R)) y, ∀ i ∈ c.axes, c.order i ≤ m := by
  constructor
  · intro b y hy c
    exact Finset.sup_le_iff.mp ((c.exponent _).mp ((v.multiplicity_le x m).mp b y hy))
  intro b
  by_cases h : x ∈ singular R
  · obtain ⟨y,c,e,u⟩ := v.max_chart h
    rw [u]
    exact Finset.sup_le_iff.mpr (b y e c)
  rw [(v.multiplicity_zero x).mpr h]
  exact Nat.zero_le _

theorem exceeds_iff (x : R.space) (m : ℕ) :
    m < v.maxMultiplicity x ↔
      ∃ y : T.space, π.val.base y = x ∧
        ∃ (c : Coordinates (extendIdeal π (singularIdeal R)) y) (i : Fin c.chart.dim),
          i ∈ c.axes ∧ m < c.order i := by
  rw [← not_le,v.max_in_charts]
  push Not
  rfl

theorem multiplicity_one (b : x ∈ singular R) :
    v.maxMultiplicity x = 1 ↔ ∀ y : T.space, π.val.base y = x →
      ((extendIdeal π (singularIdeal R)).atPoint y).IsRadical := by
  have z : 1 ≤ v.maxMultiplicity x :=
    Nat.pos_of_ne_zero (mt (v.multiplicity_zero x).mp (not_not.mpr b))
  rw [le_antisymm_iff,and_iff_left z,v.multiplicity_le]
  refine forall_congr' fun y => forall_congr' fun hy => ?_
  have a : y ∈ (extendIdeal π (singularIdeal R)).support := by
    rw [extend_support,singular_support v.order.target.target,mem_preimage,hy]
    exact b
  rw [← index_one v.order.target.source a,← index_le v.order.target.source]
  have k : 1 ≤ ReducedExceptional.index v.order.target.source
      (extendIdeal π (singularIdeal R)) y :=
    Nat.pos_of_ne_zero (mt (index_zero _ _ _).mp (not_not.mpr a))
  rw [le_antisymm_iff,and_iff_left k]

end ResolvedFamily

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
