module

public import ANNS.ChapterIII.TowerConnectedTest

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

/-- A compact connected singular locus suffices as input for the compact
component case, even if the lengths of the local resolutions are unbounded. -/
theorem compact_connected_test (h : IsComplexSpace R) (hr : Reduced R)
    (hc : ∀ x ∈ singular R, IsCompact (connectedComponentIn (singular R) x)) :
    Parallel.Resolved R ↔ ∀ U : Opens R.space,
      _root_.IsConnected (singular (R.restrict U)) → IsCompact (singular (R.restrict U)) →
        Parallel.Resolvable (R.restrict U) := by
  refine ⟨fun a U _ _ => (a.pull (R.inclusion U)).witness,fun g => (by_components h hr).mpr ?_⟩
  intro x hx
  obtain ⟨U,sub,eq,c⟩ := one_component h hx
  have hs : IsCompact (singular (R.restrict U)) := by
    apply (embedding (R.inclusion U)).toIsEmbedding.isCompact_iff.mpr
    rw [eq]
    exact hc x hx
  refine ⟨_,R.inclusion U,inferInstance,?_,g U c hs⟩
  rwa [OpenLift.incl_range]

/-- Resolutions on open sets can be glued with no overlap condition on
the maps if the cover is saturated along connected singular components. -/
theorem saturated_cover {ι : Type} (h : IsComplexSpace R) (hr : Reduced R)
    (V : ι → Opens R.space) (cover : ∀ x ∈ singular R,
      ∃ k, connectedComponentIn (singular R) x ⊆ (V k : Set R.space))
    (g : ∀ k, Parallel.Resolvable (R.restrict (V k))) : Parallel.Resolved R := by
  apply (by_components h hr).mpr
  intro x hx
  obtain ⟨k,hk⟩ := cover x hx
  refine ⟨_,R.inclusion (V k),inferInstance,?_,g k⟩
  rwa [OpenLift.incl_range]

end Neighbourhoods


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
