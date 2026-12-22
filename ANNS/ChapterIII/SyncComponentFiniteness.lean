module

public import ANNS.ChapterIII.SyncComponentSources

/-! # ANNS III.2.71–72. Local finiteness across all irreducible components -/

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

/-- Both the component and the stage are retained. Different components can
use the same rational number for different stages. -/
def component_center (h : IsComplexSpace R) (Z : Set R.space)
    (p : components R Z × ℚ) : Set R.space :=
  (chosen_family h p.1.property.1.1).footprint p.2

theorem component_union (h : IsComplexSpace R) (P : components R Z) :
    (⋃ t : ℚ, component_center h Z (P,t)) = singularPart R P.val :=
  (chosen_family h P.property.1.1).footprint_union

theorem component_subset (h : IsComplexSpace R) (p : components R Z × ℚ) :
    component_center h Z p ⊆ p.1.val := by
  refine (subset_iUnion (fun t => component_center h Z (p.1,t)) p.2).trans ?_
  rw [component_union,Reduction.parts p.1.property.1.1]
  exact sdiff_subset

theorem component_finite (h : IsComplexSpace R) (ha : AnalyticSubset R Z)
    {K : Set R.space} (c : IsCompact K) :
    {p | (component_center h Z p ∩ K).Nonempty}.Finite := by
  have g := (Components.locally_finite h ha).finite_nonempty_inter_compact c
  have f := g.biUnion fun P _ =>
    ((chosen_family h P.property.1.1).footprint_finite c).image (Prod.mk P)
  refine f.subset ?_
  rintro ⟨P,t⟩ ⟨x,hx,hk⟩
  exact mem_iUnion₂.mpr ⟨P,⟨x,component_subset h (P,t) hx,hk⟩,t,⟨x,hk,hx⟩,rfl⟩

theorem components_locallyFinite (h : IsComplexSpace R) (ha : AnalyticSubset R Z) :
    LocallyFinite (component_center h Z) := by
  let _ := remark_2_30 h
  intro x
  obtain ⟨K,c,v⟩ := exists_compact_mem_nhds x
  exact ⟨K,v,component_finite h ha c⟩

theorem components_finite (h : IsComplexSpace R) (ha : AnalyticSubset R Z) (c : IsCompact Z) :
    {p | (component_center h Z p).Nonempty}.Finite := by
  refine (component_finite h ha c).subset ?_
  rintro p ⟨x,hx⟩
  exact ⟨x,hx,p.1.property.1.2.2 (component_subset h p hx)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
