module

public import ANNS.ChapterIII.TowerComponentResolution
public import ANNS.ChapterIII.TowerCurveOrCrossing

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

theorem isolated_component (h : IsComplexSpace R) {x y : R.space}
    (hy : y ∈ connectedComponentIn (singular R) x) (s : Spot R y) :
    connectedComponentIn (singular R) x = {y} := by
  have := h.hausdorff
  obtain ⟨U,hu,e,_⟩ := s
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hy)
  intro z hz
  by_contra hn
  have hcov : connectedComponentIn (singular R) x ⊆ (U : Set R.space) ∪ {y}ᶜ := by
    intro w _
    by_cases a : w = y
    · exact Or.inl (a.symm ▸ hu)
    · exact Or.inr a
  obtain ⟨w,hw,hwU,hwy⟩ := isPreconnected_connectedComponentIn
    (U : Set R.space) {y}ᶜ U.isOpen isClosed_singleton.isOpen_compl hcov
    ⟨y,hy,hu⟩ ⟨z,hz,hn⟩
  exact hwy (e.le ⟨hwU,connectedComponentIn_subset _ _ hw⟩)

theorem hyp_of_normal {x : R.space} (l : Parallel.LocalModel R x) :
    HypersurfaceAt R x := by
  obtain ⟨T,i,hi,hx,L,b,hb,hn⟩ := l
  exact ⟨T,i,hi,hx,L,b,hb,hn.1⟩

theorem pull_hypersurface_at (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (x : T.space)
    (g : HypersurfaceAt R (i.val.base x)) : HypersurfaceAt T x := by
  obtain ⟨S,a,ha,⟨y,hy⟩,N,c,b,p⟩ := g
  let V : Opens S.space := ⟨a.val.base ⁻¹' range i.val.base,
    (embedding i).isOpen_range.preimage a.val.base.hom.continuous⟩
  obtain ⟨G,u,hu,e,L,f,hf,w⟩ := shrink_hypersurface (space_out a h)
    (ReducedFunctions.reduced_open a hr) b p V
  have ha' : LocallyRingedSpace.IsOpenImmersion (u ≫ a).val := comp_open u a
  have sub : range (u ≫ a).val.base ⊆ range i.val.base := by
    rintro _ ⟨z,rfl⟩
    change u.val.base z ∈ V
    exact e.le (mem_range_self _)
  obtain ⟨j,hj,hji⟩ := sub_open (u ≫ a) i sub
  have yv : y ∈ V := ⟨x,hy.symm⟩
  obtain ⟨z,hz⟩ := e.ge yv
  refine ⟨G,j,hj,⟨z,(embedding i).injective ?_⟩,L,f,hf,w⟩
  change (j ≫ i).val.base z = _
  rw [hji]
  exact (congrArg a.val.base hz).trans hy

end Neighbourhoods


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
