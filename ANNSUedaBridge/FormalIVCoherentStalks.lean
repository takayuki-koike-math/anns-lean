module

public import ANNSUedaBridge.FormalIVSmallCompact

/-! # ANNS IV.2.15. The structure sheaf and stalks of a formal complex space -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false


open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

open ANNS.ChapterIV.SteinLimit.Compact Intrinsic
variable {R : LocRingSpC}

/-- IV.2.15. For the stalks use faithfully flat descent along the map
to the limit at a singleton. This requires no exchange of a stalk and an
infinite inverse limit. -/
theorem proposition_2_15 (h : IsFormal R) :
    CoherentRing (structureSheaf R) ∧ ∀ x, IsNoetherianRing (LocalRing R x) :=
  descent (has_compact_basis h)

end ANNS.ChapterIV.SteinLimit
