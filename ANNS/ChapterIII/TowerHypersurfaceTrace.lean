module

public import ANNS.ChapterIII.TowerHypersurfaceOpen

/-! # ANNS III.2.72. Extending locally finite towers by the identity -/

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
open AnalyticGeometry.Codimension

/-- At an isolated singularity a hypersurface chart may be chosen with
exactly one singular point. No assumption on the other singularities is used. -/
theorem chart_single (h : IsComplexSpace R) (hr : Reduced R)
    {x : R.space} (hm : HypersurfaceAt R x) {V : Set R.space}
    (hv : IsOpen V) (e : V ∩ singular R = {x}) :
    ∃ (G : LocRingSpC) (u : G ⟶ R), LocallyRingedSpace.IsOpenImmersion u.val ∧
      x ∈ range u.val.base ∧ IsCompact (singular G) ∧ ∃ (N : LocRingSpC) (f : G ⟶ N),
        ClosedEmbedding.Presentation f ∧ Hypersurface N (range f.val.base) := by
  obtain ⟨T,i,hi,⟨y,hy⟩,L,c,b,w⟩ := hm
  let W : Opens T.space := ⟨i.val.base ⁻¹' V,hv.preimage i.val.base.hom.continuous⟩
  obtain ⟨G,a,ha,eq,g⟩ := shrink_hypersurface (space_out i h)
    (ReducedFunctions.reduced_open i hr) b w W
  let u := a ≫ i
  have hu : LocallyRingedSpace.IsOpenImmersion u.val := comp_open a i
  have hx : x ∈ range u.val.base := by
    have hy' : i.val.base y ∈ V := hy.symm ▸ (e.ge rfl).1
    obtain ⟨q,hq⟩ := eq.ge hy'
    exact ⟨q,(congrArg i.val.base hq).trans hy⟩
  refine ⟨G,u,hu,hx,?_,g⟩
  have hs : singular G = u.val.base ⁻¹' {x} := by
    rw [← SingularLocus.preimage_open u,← e,preimage_inter]
    have sub : u.val.base ⁻¹' singular R ⊆ u.val.base ⁻¹' V := by
      intro z _
      change a.val.base z ∈ W
      exact eq.le (mem_range_self _)
    exact (inter_eq_right.mpr sub).symm
  rw [hs]
  exact compact_preimage_open u (singleton_subset_iff.mpr hx) isCompact_singleton

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
