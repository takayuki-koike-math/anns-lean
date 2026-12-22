module

public import ANNS.ChapterIII.SyncExceptionalSections

/-! # ANNS III.2.71–72. The reduced exceptional hypersurface of the ordered desingularization -/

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

open ReducedExceptional

namespace ResolvedFamily

theorem radical_eq (v : ResolvedFamily π) :
    radical (extendIdeal π (singularIdeal R)) = vanishing T (π.val.base ⁻¹' singular R) := by
  rw [radical_inverse v.log.principal,singular_support v.order.target.target]

theorem reduced_hypersurface (v : ResolvedFamily π) :
    IsComplexSpace (radical (extendIdeal π (singularIdeal R))).object ∧
    Reduced (radical (extendIdeal π (singularIdeal R))).object ∧
    Modules.Invertible (radical (extendIdeal π (singularIdeal R))).asModule ∧
    (radical (extendIdeal π (singularIdeal R))).support = π.val.base ⁻¹' singular R ∧
    Simple T (π.val.base ⁻¹' singular R) := by
  obtain ⟨g,r,b,s⟩ := reduced_inverse v.log.principal
  rw [singular_support v.order.target.target] at s
  exact ⟨g,r,b,s,v.log.resolve.normal⟩

theorem crossing_coordinates (v : ResolvedFamily π) {y : T.space}
    (hy : π.val.base y ∈ singular R) :
    Nonempty (Coordinates (extendIdeal π (singularIdeal R)) y) :=
  of_principal v.log.principal (by rwa [singular_support v.order.target.target])

/-- Both section ideals use the same coordinates. The second equation
is for the reduced structure on the actual inverse image of the singular set. -/
theorem crossing_equations (v : ResolvedFamily π) {y : T.space}
    (hy : π.val.base y ∈ singular R) :
    ∃ c : Coordinates (extendIdeal π (singularIdeal R)) y,
      InChart (π.val.base ⁻¹' singular R) c.chart.i c.chart.center c.axes ∧
      ∀ W : Opens (model c.chart.V).space, W ≤ c.region →
        (extendIdeal c.chart.i (extendIdeal π (singularIdeal R))).onOpen W =
          Ideal.span {powers c.chart.center c.axes c.order W} ∧
        (extendIdeal c.chart.i (vanishing T (π.val.base ⁻¹' singular R))).onOpen W =
          Ideal.span {once c.chart.center c.axes W} ∧
        ((extendIdeal c.chart.i (extendIdeal π (singularIdeal R))).onOpen W).radical =
          Ideal.span {once c.chart.center c.axes W} := by
  obtain ⟨c⟩ := v.crossing_coordinates hy
  refine ⟨c,?_,?_⟩
  · have d := c.adapted
    rwa [extend_support,singular_support v.order.target.target] at d
  intro W w
  have h := example_2_31_i v.log.resolve.smooth
  have f := (coherent_of_invertible h v.log.principal.invertible).1
  rw [← v.radical_eq,← c.radical_sections h f w]
  exact ⟨c.full_sections w,c.reduced_sections h f w,c.reduced_sections h f w⟩

end ResolvedFamily

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
