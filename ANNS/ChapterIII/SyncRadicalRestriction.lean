module

public import ANNS.ChapterIII.SyncSectionExponent

/-! # ANNS III.2.71–72. The reduced inverse image as an actual closed complex subspace -/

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

theorem radical_open (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val] :
    extendIdeal j (radical A) = radical (extendIdeal j A) := by
  rw [← nullstellensatz h A f,
    ← nullstellensatz (space_out j h) _ (extend_finite j f),
    IdentityGluing.vanishing_pull,extend_support]

theorem radical_inverse (h : Principalized A π) :
    radical (extendIdeal π A) = vanishing T (π.val.base ⁻¹' A.support) := by
  have b := example_2_31_i h.normal.1.1.1
  rw [← nullstellensatz b _ (coherent_of_invertible b h.invertible).1,extend_support]

theorem reduced_inverse (h : Principalized A π) :
    IsComplexSpace (radical (extendIdeal π A)).object ∧
    Reduced (radical (extendIdeal π A)).object ∧
    Modules.Invertible (radical (extendIdeal π A)).asModule ∧
    (radical (extendIdeal π A)).support = π.val.base ⁻¹' A.support := by
  rw [radical_inverse h]
  have s := h.normal.1.1
  obtain ⟨w,e,r,_⟩ := Reduction.canonical (example_2_31_i s.1) s.2.1
  exact ⟨e,r,invertible_hypersurface s,w⟩

/-- The isomorphism with the reduction of the full inverse image is over T. -/
theorem inverse_comparison (A : DefiningIdeal R) (π : T ⟶ R) :
    ∃ u : Reduction.object (extendIdeal π A).object ≅ (radical (extendIdeal π A)).object,
      u.hom ≫ (radical (extendIdeal π A)).inclusionMap =
        Reduction.inclusion (extendIdeal π A).object ≫ (extendIdeal π A).inclusionMap :=
  ⟨Reduction.chart _,Reduction.chart_comp _⟩

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
