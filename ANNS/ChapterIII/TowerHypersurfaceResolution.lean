module

public import ANNS.ChapterIII.TowerCurveOrCrossing
public import ANNS.ChapterIII.MarkedHypersurfaceDropResolution

/-! # ANNS III.2.72. Isolated hypersurfaces and mixed singularity models -/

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

/-- The clopen-chart version of III.2.72 when each chart admits a
hypersurface presentation. Neither the whole singular locus nor the
whole ambient space need be compact. -/
theorem hypersurface_charts (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, ∃ U : Opens R.space, x ∈ U ∧
      IsCompact (singular R ∩ (U : Set R.space)) ∧
      ∃ (L : LocRingSpC) (c : R.restrict U ⟶ L),
        ClosedEmbedding.Presentation c ∧ Hypersurface L (range c.val.base)) :
    Parallel.Resolved R := by
  have := h.hausdorff
  apply clopen_charts h hr
  intro x hx
  obtain ⟨U,hu,hc,L,c,b,w⟩ := g x hx
  let i := R.inclusion U
  have sub : singular R ∩ (U : Set R.space) ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    exact inter_subset_right
  have hs := compact_preimage_open i sub hc
  have e : i.val.base ⁻¹' (U : Set R.space) = univ :=
    eq_univ_of_forall (fun z => z.property)
  rw [preimage_inter,SingularLocus.preimage_open i,e,inter_univ] at hs
  exact ⟨U,hu,hc.isClosed,Parallel.of_finite (Marked.hypersurface_2_72
    (space_out i h) (ReducedFunctions.reduced_open i hr) hs c b w)⟩

theorem isolated_hypersurface_spot (h : IsComplexSpace R) (hr : Reduced R)
    {x : R.space} (hm : HypersurfaceAt R x) {V : Set R.space}
    (hv : IsOpen V) (e : V ∩ singular R = {x}) : Spot R x := by
  obtain ⟨G,u,hu,hx,hc,N,f,b,w⟩ := chart_single h hr hm hv e
  have a := Marked.hypersurface_2_72 (space_out u h) (ReducedFunctions.reduced_open u hr)
    hc f b w
  let U : Opens R.space := ⟨V ∩ range u.val.base,hv.inter (embedding u).isOpen_range⟩
  have hU : x ∈ U := ⟨(e.ge rfl).1,hx⟩
  obtain ⟨j,hj,_⟩ := sub_open (R.inclusion U) u (by
    rw [OpenLift.incl_range]
    exact inter_subset_right)
  exact ⟨U,hU,subset_antisymm (fun y hy => e.le ⟨hy.1.1,hy.2⟩)
    (singleton_subset_iff.mpr ⟨hU,(e.ge rfl).2⟩),(Parallel.of_finite a).pull j⟩

end Neighbourhoods


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
