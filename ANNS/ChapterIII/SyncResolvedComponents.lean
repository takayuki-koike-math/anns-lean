module

public import ANNS.ChapterIII.SyncComponentProper

/-! # ANNS III.2.71–72. Ordinary intersection sources without a resolution input -/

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
open Components
variable {h : IsComplexSpace R} {ha : AnalyticSubset R Z}

theorem resolved_components (h : IsComplexSpace R) (ha : AnalyticSubset R Z) :
    ∃ (u : Intersection.Sources R Z)
      (a : ∀ P, ResolvedFamily (u P).map),
      IsProperMap (totalMap u) ∧ range (totalMap u) = Z ∧
      (∀ P, ConnectedSpace (u P).domain.space) ∧
      LocallyFinite (fun p : components R Z × ℚ => (a p.1).footprint p.2) ∧
      (∀ P, (⋃ t, (a P).footprint t) = singularPart R P.val) ∧
      (∀ P, Simple (u P).domain ((u P).project ⁻¹' singularPart R P.val)) ∧
      (IsCompact Z →
        {p : components R Z × ℚ | ((a p.1).footprint p.2).Nonempty}.Finite) := by
  let u := component_sources h Z
  exact ⟨u,fun P => chosen_family h P.property.1.1,total_proper h ha u,total_range h ha u,
    fun P => Intersection.connected_up (u P) h P.property.1.1 P.property.1.2.1,
    components_locallyFinite h ha,component_union h,
    fun P => exceptional_crossings (chosen_family h P.property.1.1),components_finite h ha⟩

/-- Prime components carry the same choice as when used through the
component-indexed interface. For compact primes the whole sequence is finite. -/
theorem resolved_primes (h : IsComplexSpace R) :
    ∃ r : Intersection.Resolver R, ∀ (P : Weil.Component R) (c : IsCompact P.val),
      ∃ a : ResolvedFamily (r P c).map,
        CompactSpace (r P c).domain.space ∧ ConnectedSpace (r P c).domain.space ∧
        Simple (r P c).domain ((r P c).project ⁻¹' singularPart R P.val) ∧
        LogResolution (singularIdeal (subspace R P.val)) (r P c).map ∧
        ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ (a.footprint t).Nonempty) ∧
          a.order.ChainAt (𝟙 _) (𝟙 _) (r P c).map l ∧
          Steps (r P c).map (singular (subspace R P.val)) l.length :=
  ⟨prime_resolver h,fun P c => ⟨chosen_family h P.property.1,
    compact_source h P.property.1 P.property.2.1 c⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
