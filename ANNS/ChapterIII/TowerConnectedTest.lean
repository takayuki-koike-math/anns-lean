module

public import ANNS.ChapterIII.TowerComponentResolution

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

theorem connected_of_image {A : Set T.space} (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : _root_.IsConnected (i.val.base '' A)) : _root_.IsConnected A := by
  have emb := embedding i
  refine ⟨h.1.of_image,?_⟩
  intro U V hu hv cov a b
  have c : i.val.base '' A ⊆ i.val.base '' U ∪ i.val.base '' V := by
    rw [← image_union]
    exact image_mono cov
  obtain ⟨x,hx,hU⟩ := a
  obtain ⟨y,hy,hV⟩ := b
  obtain ⟨_,⟨p,hp,rfl⟩,⟨u,hu',eu⟩,v,hv',ev⟩ :=
    h.2 _ _ (emb.isOpenMap _ hu) (emb.isOpenMap _ hv) c
      ⟨_,mem_image_of_mem _ hx,mem_image_of_mem _ hU⟩
      ⟨_,mem_image_of_mem _ hy,mem_image_of_mem _ hV⟩
  exact ⟨p,hp,emb.injective eu ▸ hu',emb.injective ev ▸ hv'⟩

theorem one_component (h : IsComplexSpace R)
    {x : R.space} (hx : x ∈ singular R) :
    ∃ U : Opens R.space,
      connectedComponentIn (singular R) x ⊆ (U : Set R.space) ∧
      (R.inclusion U).val.base '' singular (R.restrict U) =
        connectedComponentIn (singular R) x ∧
      _root_.IsConnected (singular (R.restrict U)) := by
  obtain ⟨U,_,_,e⟩ := isolate_component h hx isOpen_univ (subset_univ _)
  let j := R.inclusion U
  have he : j.val.base '' singular (R.restrict U) =
      connectedComponentIn (singular R) x := by
    rw [← SingularLocus.preimage_open j,image_preimage_eq_inter_range,OpenLift.incl_range,e]
  refine ⟨U,e.ge.trans inter_subset_right,he,connected_of_image j ?_⟩
  rw [he]
  exact ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩

/-- The unrestricted existence problem reduces to the case of a nonempty
connected singular locus. Only open subspaces of the given space are used. -/
theorem connected_test (h : IsComplexSpace R) (hr : Reduced R) :
    Parallel.Resolved R ↔ ∀ U : Opens R.space,
      _root_.IsConnected (singular (R.restrict U)) → Parallel.Resolvable (R.restrict U) := by
  refine ⟨fun a U _ => (a.pull (R.inclusion U)).witness,fun g => (by_components h hr).mpr ?_⟩
  intro x hx
  obtain ⟨U,sub,_,c⟩ := one_component h hx
  refine ⟨_,R.inclusion U,inferInstance,?_,g U c⟩
  rwa [OpenLift.incl_range]

end Neighbourhoods


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
