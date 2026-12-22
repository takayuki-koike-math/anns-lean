module

public import ANNS.ChapterIII.SyncComponentFiniteness

/-! # ANNS III.2.71–72. Properness on the entire disjoint sum of component resolutions -/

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

/-- The topological sum of the actual smooth sources. -/
abbrev Total (u : Intersection.Sources R Z) :=
  Σ P : components R Z, (u P).domain.space

def totalMap (u : Intersection.Sources R Z) (y : Total u) : R.space :=
  (u y.1).project y.2

theorem total_range (h : IsComplexSpace R) (ha : AnalyticSubset R Z)
    (u : Intersection.Sources R Z) : range (totalMap u) = Z := by
  ext x
  constructor
  · rintro ⟨⟨P,y⟩,rfl⟩
    exact P.property.1.2.2 (((u P).image P.property.1.1).le (mem_range_self y))
  intro hx
  obtain ⟨P,hP,hx⟩ := (Components.cover h ha).ge hx
  let Q : components R Z := ⟨P,hP⟩
  obtain ⟨y,e⟩ := ((u Q).image Q.property.1.1).ge hx
  exact ⟨⟨Q,y⟩,e⟩

theorem total_preimage (u : Intersection.Sources R Z) (K : Set R.space) :
    totalMap u ⁻¹' K = ⋃ P ∈ {P : components R Z | (P.val ∩ K).Nonempty},
      (Sigma.mk (β := fun Q : components R Z => (u Q).domain.space) P) '' ((u P).project ⁻¹' K) := by
  ext y
  constructor
  · rcases y with ⟨P,v⟩
    intro h
    have e : (u P).project v ∈ P.val := ((u P).image P.property.1.1).le (mem_range_self v)
    exact mem_iUnion₂.mpr ⟨P,⟨_,e,h⟩,v,h,rfl⟩
  intro h
  obtain ⟨P,_,v,hv,rfl⟩ := mem_iUnion₂.mp h
  exact hv

theorem total_proper (h : IsComplexSpace R) (ha : AnalyticSubset R Z)
    (u : Intersection.Sources R Z) : IsProperMap (totalMap u) := by
  let _ := h.hausdorff
  let _ := remark_2_30 h
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_sigma (fun P => (u P).proper.continuous),?_⟩
  intro K c
  rw [total_preimage]
  apply ((Components.locally_finite h ha).finite_nonempty_inter_compact c).isCompact_biUnion
  exact fun P _ => ((u P).proper.isCompact_preimage c).image continuous_sigmaMk

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
