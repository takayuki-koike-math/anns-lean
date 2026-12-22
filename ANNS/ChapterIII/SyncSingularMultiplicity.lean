module

public import ANNS.ChapterIII.SyncFiberBounds

/-! # ANNS III.2.71–72. The maximum multiplicity over a point of the original complex space -/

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

include v in
theorem total_finite : LocallyFinitelyGenerated (extendIdeal π (singularIdeal R)).asModule :=
  (coherent_of_invertible v.order.target.source v.log.principal.invertible).1

/-- Largest multiplicity seen over x in a fixed ordered resolution. -/
def maxMultiplicity (v : ResolvedFamily π) (x : R.space) : ℕ :=
  fiberIndex v.order.target.source v.total_finite v.order.target.proper x

theorem multiplicity_le (x : R.space) (m : ℕ) :
    v.maxMultiplicity x ≤ m ↔ ∀ y : T.space, π.val.base y = x →
      BoundAt (extendIdeal π (singularIdeal R)) y m :=
  fiberIndex_le _ _ _ x m

theorem multiplicity_at (x : R.space) :
    ∃ y : T.space, π.val.base y = x ∧
      ReducedExceptional.index v.order.target.source (extendIdeal π (singularIdeal R)) y =
        v.maxMultiplicity x :=
  fiberIndex_attained _ _ _ (v.order.target.onto x)

theorem multiplicity_zero (x : R.space) :
    v.maxMultiplicity x = 0 ↔ x ∉ singular R := by
  obtain ⟨y,rfl,e⟩ := v.multiplicity_at x
  rw [← e,index_zero,extend_support,singular_support v.order.target.target]
  rfl

theorem max_chart (b : x ∈ singular R) :
    ∃ (y : T.space) (c : Coordinates (extendIdeal π (singularIdeal R)) y),
      π.val.base y = x ∧ v.maxMultiplicity x = c.axes.sup c.order := by
  obtain ⟨y,h,e⟩ := v.multiplicity_at x
  obtain ⟨c⟩ := v.crossing_coordinates (y := y) (by rwa [h])
  exact ⟨y,c,h,e.symm.trans (c.index_eq _)⟩

theorem analytic_multiplicity (m : ℕ) : AnalyticSubset R {x | m < v.maxMultiplicity x} :=
  fiber_high_analytic _ v.order.target.target v.total_finite v.order.target.proper m

theorem locallyFinite_multiplicity :
    LocallyFinite (fun m : ℕ => {x | m < v.maxMultiplicity x}) :=
  high_locallyFinite _ v.order.target.target v.total_finite v.order.target.proper

theorem upper_multiplicity : UpperSemicontinuous v.maxMultiplicity :=
  fiber_upper _ v.order.target.target v.total_finite v.order.target.proper

end ResolvedFamily

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
