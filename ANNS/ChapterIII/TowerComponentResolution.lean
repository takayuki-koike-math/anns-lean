module

public import ANNS.ChapterIII.TowerAnalyticComponents

/-! # ANNS III.2.72. Connected components of analytic sets and singular loci -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Neighbourhoods
open AnalyticGeometry.Codimension Dimension

/-- A component of the singular locus admits an open neighbourhood
meeting the singular locus in precisely that component. -/
theorem isolate_component (h : IsComplexSpace R)
    {x : R.space} (hx : x ∈ singular R) {V : Set R.space} (ho : IsOpen V)
    (hs : connectedComponentIn (singular R) x ⊆ V) :
    ∃ U : Opens R.space, x ∈ U ∧ (U : Set R.space) ⊆ V ∧
      singular R ∩ (U : Set R.space) = connectedComponentIn (singular R) x := by
  let C := connectedComponentIn (singular R) x
  have m : x ∈ C := mem_connectedComponentIn hx
  refine ⟨⟨V \ (singular R \ C),ho.sdiff (closed_except_component h (SingularLocus.analytic h) x)⟩,
    ⟨hs m,fun p => p.2 m⟩,sdiff_subset,?_⟩
  apply Subset.antisymm
  · exact fun _ hy => by_contra fun hn => hy.2.2 ⟨hy.1,hn⟩
  · exact fun _ hy => ⟨connectedComponentIn_subset _ _ hy,hs hy,fun p => p.2 hy⟩

theorem singular_component_closed (h : IsComplexSpace R) (x : R.space) :
    IsClosed (connectedComponentIn (singular R) x) := by
  apply closed_component_union h (SingularLocus.analytic h) (connectedComponentIn_subset _ _)
  intro y hy
  exact (connectedComponentIn_eq hy).ge

/-- It suffices to resolve one neighbourhood of each connected component
of the singular locus. Neither compactness nor compatibility between the
chosen neighbourhoods is needed. -/
theorem by_components (h : IsComplexSpace R) (hr : Reduced R) :
    Parallel.Resolved R ↔ ∀ x ∈ singular R, ∃ (T : LocRingSpC) (i : T ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val ∧
      connectedComponentIn (singular R) x ⊆ range i.val.base ∧
      Parallel.Resolvable T := by
  constructor
  · intro a x _
    let i := R.inclusion ⊤
    refine ⟨_,i,inferInstance,?_,(a.pull i).witness⟩
    rw [OpenLift.incl_range]
    exact subset_univ _
  intro g
  apply clopen_charts h hr
  intro x hx
  obtain ⟨T,i,hi,hs,b⟩ := g x hx
  obtain ⟨U,hu,sub,eq⟩ := isolate_component h hx (embedding i).isOpen_range hs
  obtain ⟨j,hj,_⟩ := sub_open (R.inclusion U) i (by rwa [OpenLift.incl_range])
  exact ⟨U,hu,eq.symm ▸ singular_component_closed h x,b.pull j⟩

end Neighbourhoods


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
