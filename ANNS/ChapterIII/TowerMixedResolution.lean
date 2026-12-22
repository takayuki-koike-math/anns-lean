module

public import ANNS.ChapterIII.TowerHypersurfaceResolution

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

/-- Each singularity may independently have a normal crossing model,
belong to a curve, or be an isolated hypersurface singularity. -/
theorem mixed_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, Parallel.LocalModel R x ∨ localDim R x ≤ 1 ∨
      (HypersurfaceAt R x ∧ ∃ V : Set R.space, IsOpen V ∧ V ∩ singular R = {x})) :
    Parallel.Resolved R := by
  apply nc_or_spot h hr
  intro x hx
  rcases g x hx with a|d|⟨b,V,hV,e⟩
  · exact .inl a
  · exact .inr (curve_spot h hr hx d)
  · exact .inr (isolated_hypersurface_spot h hr b hV e)

/-- Arbitrarily many isolated hypersurface singularities, possibly of
unbounded dimension. No global embedding and no uniform length are required. -/
theorem isolated_hypersurfaces (h : IsComplexSpace R) (hr : Reduced R)
    (d : _root_.IsDiscrete (singular R))
    (g : ∀ x ∈ singular R, HypersurfaceAt R x) :
    Parallel.Resolved R :=
  mixed_2_72 h hr fun x hx => .inr (.inr
    ⟨g x hx,isDiscrete_iff_forall_mem_exists_isOpen.mp d x hx⟩)

/-- With III.2.71 in place it suffices, for an arbitrary discrete singular
locus, to resolve each germ by a finite sequence with smooth source. -/
theorem isolated_germs (h : IsComplexSpace R) (hr : Reduced R)
    (d : _root_.IsDiscrete (singular R)) :
    Parallel.Resolved R ↔
      ∀ x ∈ singular R, Separated.NearPoint (singularIdeal R) x False False :=
  isolated_finite_iff Marked.principalization_input h hr d

end Neighbourhoods


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
