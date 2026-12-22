module

public import ANNS.ChapterIII.SyncFiniteVisibility

/-! # ANNS III.2.71–72. A single proper smooth model of an analytic subset with its actual centers -/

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

open LocalBlowups Integration
variable {R T G J : LocRingSpC} {π : T ⟶ R} {A Z : Set R.space} {n : ℕ}
variable {s : Integration.Source R Z} {U : Opens R.space} {t : ℚ}

namespace ResolvedFamily

theorem footprint_center (a : ResolvedFamily s.map) (t : ℚ) :
    a.footprint t =
      ((a.order.level (LowerSet.Iio t)).proj ≫ (vanishing R Z).inclusionMap).val.base ''
        a.order.center t := by
  unfold footprint
  rw [← a.order.projects,Set.image_image]
  rfl

theorem footprint_nonempty (a : ResolvedFamily s.map) (t : ℚ) :
    (a.footprint t).Nonempty ↔ (a.order.center t).Nonempty := by
  rw [a.footprint_center,Set.image_nonempty]

theorem compact_part (a : ResolvedFamily s.map) (c : IsCompact (singularPart R Z)) :
    LogResolution (singularIdeal (subspace R Z)) s.map ∧
      ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ (a.footprint t).Nonempty) ∧
        a.order.ChainAt (𝟙 _) (𝟙 _) s.map l ∧
        Steps s.map (singular (subspace R Z)) l.length := by
  obtain ⟨p,l,u,m,w⟩ := a.compact (compact_singular_part c)
  exact ⟨p,l,u,fun t => (m t).trans (a.footprint_nonempty t).symm,w⟩

end ResolvedFamily

/-- A proper smooth parametrization of the analytic set, preserving the
actual ordered resolution of its reduction, even in a nonreduced ambient space. -/
theorem resolved_subset (h : IsComplexSpace R) (ha : AnalyticSubset R Z) :
    ∃ (s : Integration.Source R Z) (a : ResolvedFamily s.map),
      IsProperMap s.project ∧ range s.project = Z ∧
      IsoOver s.map (smoothOpen (subspace R Z)) ∧
      Simple s.domain (s.project ⁻¹' singularPart R Z) ∧
      LocallyFinite a.footprint ∧ (⋃ t, a.footprint t) = Z \ regularPart R Z ∧
      (IsCompact (singularPart R Z) →
        LogResolution (singularIdeal (subspace R Z)) s.map ∧
        ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ (a.footprint t).Nonempty) ∧
          a.order.ChainAt (𝟙 _) (𝟙 _) s.map l ∧
          Steps s.map (singular (subspace R Z)) l.length) := by
  obtain ⟨s,⟨a⟩⟩ := resolved_source h ha
  exact ⟨s,a,s.proper,s.image ha,a.log.resolve.regular,exceptional_crossings a,
    a.footprint_locallyFinite h,a.footprint_union.trans (parts ha),a.compact_part⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
