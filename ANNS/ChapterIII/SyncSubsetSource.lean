module

public import ANNS.ChapterIII.SyncOrderedResolutionTheorem
public import ANNS.ChapterIII.RegularCycleSource

/-! # ANNS III.2.71–72. Resolving an arbitrary analytic subset -/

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

/-- The ambient space need not be reduced. We take the canonical reduced
structure on the subset once, and keep the ordered family for this very source. -/
theorem resolved_source (h : IsComplexSpace R) (ha : AnalyticSubset R Z) :
    ∃ s : Integration.Source R Z, Nonempty (ResolvedFamily s.map) := by
  obtain ⟨_,g,r,_⟩ := Reduction.canonical h ha
  obtain ⟨T,p,⟨a⟩⟩ := ResolvedFamily.exists_family g r
  exact ⟨⟨T,p,a.log.smooth,a.log.resolve.modification⟩,⟨a⟩⟩

theorem exceptional_part (s : Integration.Source R Z) :
    s.project ⁻¹' singularPart R Z = s.map.val.base ⁻¹' singular (subspace R Z) := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    have e : y = s.map.val.base x := Subtype.ext he
    change s.map.val.base x ∈ singular (subspace R Z)
    rwa [← e]
  exact fun hx => ⟨_,hx,rfl⟩

theorem exceptional_crossings (a : ResolvedFamily s.map) :
    Simple s.domain (s.project ⁻¹' singularPart R Z) := by
  rw [exceptional_part s]
  exact a.log.resolve.normal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
