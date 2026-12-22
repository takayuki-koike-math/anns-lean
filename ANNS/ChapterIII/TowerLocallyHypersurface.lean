module

public import ANNS.ChapterIII.TowerMixedComponents
public import ANNS.ChapterIII.TowerOpenCoverTest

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

/-- Restrict even a pointwise hypersurface presentation, allowing the
ambient manifold to depend on the singular point. -/
theorem pull_hypersurface (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R)
    (g : Marked.LocallyHypersurface R) : Marked.LocallyHypersurface T := by
  intro x hx
  have hx' : i.val.base x ∈ singular R := by
    change x ∈ i.val.base ⁻¹' singular R
    rwa [SingularLocus.preimage_open]
  obtain ⟨S,N,a,c,ha,b,p,u⟩ := g _ hx'
  obtain ⟨L,j,hj,w,M,f,v,z⟩ := pull_hypersurface_at i h hr x ⟨S,a,ha,b,N,c,p,u⟩
  exact ⟨L,M,j,f,hj,w,v,z⟩

/-- III.2.72 for spaces locally embedded as hypersurfaces. Compactness is
required only component by component on the singular locus. -/
theorem locally_hypersurface_components (h : IsComplexSpace R) (hr : Reduced R)
    (hc : ∀ x ∈ singular R, IsCompact (connectedComponentIn (singular R) x))
    (g : Marked.LocallyHypersurface R) : Parallel.Resolved R := by
  apply component_cases h hr
  intro x hx
  obtain ⟨S,N,a,c,ha,b,p,u⟩ := g _ hx
  exact Or.inr (Or.inr ⟨hc x hx,S,a,ha,b,N,c,p,u⟩)

end Neighbourhoods


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
