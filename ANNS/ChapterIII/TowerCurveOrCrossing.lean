module

public import ANNS.ChapterIII.TowerSingularPieces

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
open Dimension

theorem spot_of_chart (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    {x : R.space} (s : x ∈ singular R) (u : x ∈ range i.val.base)
    (d : _root_.IsDiscrete (singular T)) (b : Parallel.Resolvable T) :
    Spot R x := by
  obtain ⟨y,rfl⟩ := u
  rw [← SingularLocus.preimage_open i] at d
  obtain ⟨V,hV,e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp d y s
  let U : Opens R.space := ⟨i.val.base '' V,(embedding i).isOpenMap _ hV⟩
  have hu : i.val.base y ∈ U := ⟨y,(e.ge rfl).1,rfl⟩
  refine ⟨U,hu,subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hu,s⟩),?_⟩
  · rintro _ ⟨⟨z,hz,rfl⟩,ht⟩
    exact congrArg i.val.base (show z = y from e.le ⟨hz,ht⟩)
  obtain ⟨j,hj,_⟩ := sub_open (R.inclusion U) i (by
    rw [OpenLift.incl_range]
    exact image_subset_range _ _)
  exact b.pull j

theorem curve_spot (h : IsComplexSpace R) (hr : Reduced R)
    {x : R.space} (s : x ∈ singular R) (a : localDim R x ≤ 1) : Spot R x := by
  obtain ⟨U,hx,d⟩ := formula_161 h x
  let i := R.inclusion U
  have hd (p : (R.restrict U).space) : localDim (R.restrict U) p ≤ 1 := by
    rw [← open_eq i]
    exact (d _ p.property).trans a
  have h' := space_out i h
  have hr' := ReducedFunctions.reduced_open i hr
  obtain ⟨T,π,_,_,_,e,t,_⟩ := CurveBlowup.Exhaustion.remark_2_72 h' hr' hd
  exact spot_of_chart i s ⟨⟨x,hx⟩,rfl⟩ (Curve.centers h' hr' hd).1 ⟨T,π,e,⟨t⟩⟩

/-- The dimension bound is only at singular points not admitting a local
normal-crossing hypersurface model. Smooth components can be arbitrary. -/
theorem curve_or_crossing (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, localDim R x ≤ 1 ∨ Parallel.LocalModel R x) :
    Parallel.Resolved R := by
  apply nc_or_spot h hr
  exact fun x hx => (g x hx).symm.imp_right (curve_spot h hr hx)

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
