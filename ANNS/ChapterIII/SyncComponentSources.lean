module

public import ANNS.ChapterIII.SyncResolvedSubset
public import ANNS.ChapterIII.IntersectionCycle
public import ANNS.ChapterIII.IntersectionSource
public import ANNS.ChapterIII.OkaGlobalComponents

/-! # ANNS III.2.71–72. Compatible choices for components and compact prime divisors -/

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

/-- The same choice of geometric source is used wherever the given set occurs. -/
def chosen_source (h : IsComplexSpace R) (ha : AnalyticSubset R Z) : Integration.Source R Z :=
  (resolved_source h ha).choose

def chosen_family (h : IsComplexSpace R) (ha : AnalyticSubset R Z) :
    ResolvedFamily (chosen_source h ha).map :=
  (resolved_source h ha).choose_spec.some

def component_sources (h : IsComplexSpace R) (Z : Set R.space) : Intersection.Sources R Z :=
  fun P => chosen_source h P.property.1.1

def prime_resolver (h : IsComplexSpace R) : Intersection.Resolver R :=
  fun P _ => chosen_source h P.property.1

theorem same_source (h : IsComplexSpace R) (P : components R Z)
    (b : Weil.IsPrimeDivisor R P.val) (c : IsCompact P.val) :
    component_sources h Z P = prime_resolver h ⟨P.val,b⟩ c := rfl

theorem compact_singular_of_compact (ha : AnalyticSubset R Z) (c : IsCompact Z) :
    IsCompact (singularPart R Z) := by
  apply c.of_isClosed_subset (singularPart_closed R Z)
  rw [Reduction.parts ha]
  exact sdiff_subset

theorem compact_source (h : IsComplexSpace R) (ha : AnalyticSubset R Z)
    (i : Components.Irreducible R Z) (c : IsCompact Z) :
    let s := chosen_source h ha
    let a := chosen_family h ha
    CompactSpace s.domain.space ∧ ConnectedSpace s.domain.space ∧
      Simple s.domain (s.project ⁻¹' singularPart R Z) ∧
      LogResolution (singularIdeal (subspace R Z)) s.map ∧
      ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ (a.footprint t).Nonempty) ∧
        a.order.ChainAt (𝟙 _) (𝟙 _) s.map l ∧
        Steps s.map (singular (subspace R Z)) l.length := by
  intro s a
  exact ⟨Intersection.compact_up s ha c,Intersection.connected_up s h ha i,
    exceptional_crossings a,a.compact_part (compact_singular_of_compact ha c)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
