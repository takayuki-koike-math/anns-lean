module

public import ANNS.ChapterIII.TowerComponentCriterion
public import ANNS.ChapterIII.SamuelNearFinite
public import ANNS.ChapterIII.MarkedPrincipalizationInput
public import ANNS.ChapterIII.LocalBlowFactor

/-! # ANNS III.2.72. Resolutions for reduced spaces with compact singular components -/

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
open OpenRestriction OpenRestriction.Levels

/-- A finite sequence suffices on one neighbourhood of every compact
set. There is no compatibility condition with any other neighbourhood. -/
theorem finite_neighbourhood (h : IsComplexSpace R) (hr : Reduced R)
    {K : Set R.space} (hc : IsCompact K) : SmoothNear R K := by
  obtain ⟨U,k,_,T,π,g,_,_,_,⟨n,s⟩,_⟩ := Marked.CompactPart.finite_near h hr hc
  exact ⟨_,R.inclusion U,inferInstance,by rw [OpenLift.incl_range];exact k,T,π,n,g,s⟩

/-- ANNS III.2.72 for compact singular components. The singular locus
need not itself be compact. No uniform bound on the individual lengths
or global desingularization input is used. -/
theorem resolve_compact_components (h : IsComplexSpace R) (hr : Reduced R)
    (hc : ∀ x ∈ singular R, IsCompact (connectedComponentIn (singular R) x)) :
    Parallel.Resolved R :=
  (component_iff Marked.principalization_input h hr hc).mpr fun x hx =>
    finite_neighbourhood h hr (hc x hx)

/-- The same conclusion in the language of locally factored maps. -/
theorem desingularize_compact_components (h : IsComplexSpace R) (hr : Reduced R)
    (hc : ∀ x ∈ singular R, IsCompact (connectedComponentIn (singular R) x)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LocalBlowups.Desingularization π :=
  LocalBlowups.of_resolved (resolve_compact_components h hr hc)

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
