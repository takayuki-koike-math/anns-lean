module

public import ANNS.ChapterIII.TowerMixedResolution
public import ANNS.ChapterIII.TowerComponentCriterion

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

/-- A single hypersurface presentation on a neighbourhood of K. -/
def HypersurfaceNear (R : LocRingSpC) (K : Set R.space) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    K ⊆ range i.val.base ∧ ∃ (L : LocRingSpC) (c : T ⟶ L),
      ClosedEmbedding.Presentation c ∧ Hypersurface L (range c.val.base)

/-- The neighbourhood may be different for each component. Shrink it around
a compact trace before applying finite resolution of hypersurfaces. -/
theorem of_hypersurface_near (h : IsComplexSpace R) (hr : Reduced R)
    {x : R.space} (hx : x ∈ singular R)
    (hc : IsCompact (connectedComponentIn (singular R) x))
    (g : HypersurfaceNear R (connectedComponentIn (singular R) x)) :
    SmoothNear R (connectedComponentIn (singular R) x) := by
  have := h.hausdorff
  have := remark_2_30 h
  obtain ⟨T,i,hi,hs,L,c,b,w⟩ := g
  obtain ⟨O,ho,hu,hsub,hc'⟩ := compact_trace (singular_closed R) hx hc
    (embedding i).isOpen_range hs
  let V : Opens T.space := ⟨i.val.base ⁻¹' O,ho.preimage i.val.base.hom.continuous⟩
  obtain ⟨G,a,ha,e,N,f,hf,p⟩ := shrink_hypersurface (space_out i h)
    (ReducedFunctions.reduced_open i hr) b w V
  let u := a ≫ i
  have hu' : LocallyRingedSpace.IsOpenImmersion u.val := comp_open a i
  have eq : range u.val.base = O := by
    change range (i.val.base ∘ a.val.base) = O
    rw [range_comp,e]
    exact (image_preimage_eq_inter_range).trans (inter_eq_self_of_subset_left hsub)
  have sc : IsCompact (singular G) := by
    have hq := compact_preimage_open u
      (show singular R ∩ O ⊆ range u.val.base from eq.symm ▸ inter_subset_right) hc'
    have e' : u.val.base ⁻¹' O = univ := eq_univ_of_forall fun z => eq.le (mem_range_self z)
    rwa [preimage_inter,SingularLocus.preimage_open u,e',inter_univ] at hq
  have sol := Parallel.of_finite (Marked.hypersurface_2_72
    (space_out u h) (ReducedFunctions.reduced_open u hr) sc f hf p)
  obtain ⟨M,π,k,⟨t⟩⟩ := sol
  obtain ⟨n,s⟩ := t.compact sc
  refine ⟨G,u,hu',?_,M,π,n,k.1.1.1,s⟩
  rw [eq]
  intro y hy
  by_contra hn
  let A := singular R ∩ O
  have cov : connectedComponentIn (singular R) x ⊆ O ∪ Aᶜ :=
    fun z _ => or_iff_not_imp_left.mpr fun hz hA => hz hA.2
  obtain ⟨z,hz,zo,za⟩ := isPreconnected_connectedComponentIn O Aᶜ ho
    hc'.isClosed.isOpen_compl cov ⟨x,mem_connectedComponentIn hx,hu⟩ ⟨y,hy,fun hA => hn hA.2⟩
  exact za ⟨connectedComponentIn_subset _ _ hz,zo⟩

/-- When each connected component of the singular locus is compact, one
finite sequence per component suffices. The lengths may be unbounded. -/
theorem components_iff (h : IsComplexSpace R) (hr : Reduced R)
    (hc : ∀ x ∈ singular R, IsCompact (connectedComponentIn (singular R) x)) :
    Parallel.Resolved R ↔ ∀ x ∈ singular R, SmoothNear R (connectedComponentIn (singular R) x) :=
  component_iff Marked.principalization_input h hr hc

/-- A single ambient hypersurface model near each compact component
suffices, even if the singular locus itself is noncompact. -/
theorem hypersurface_components (h : IsComplexSpace R) (hr : Reduced R)
    (hc : ∀ x ∈ singular R, IsCompact (connectedComponentIn (singular R) x))
    (g : ∀ x ∈ singular R, HypersurfaceNear R (connectedComponentIn (singular R) x)) :
    Parallel.Resolved R :=
  (components_iff h hr hc).mpr fun x hx => of_hypersurface_near h hr hx (hc x hx) (g x hx)

end Neighbourhoods


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
