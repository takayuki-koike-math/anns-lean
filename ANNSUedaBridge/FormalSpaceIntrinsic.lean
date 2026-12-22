module

public import ANNSUedaBridge.FormalSpaceValues
public import ANNSUedaBridge.FormalSpaceClosedJets

/-! # ANNS IV.2.18. Reading the intrinsic ideal using the analytic closed jets -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace FormalSpace
open JetStage


variable {A B : Opens J.base} {p : J.base}

variable (J)

set_option maxHeartbeats 112000

abbrev vanishingIdeal (p : J.base) : Ideal (Stalk J p) :=
  (Intrinsic.ideal (object J)).atPoint p

theorem entry_vanishing (p : J.base) (a : LocalRing R p.val) :
    Model.entry J p a ∈ vanishingIdeal J p ↔
      a ∈ (vanishing R J.support).atPoint p.val := by
  have e : range (inclusionMap J).val.base = J.support := Subtype.range_coe (s:=J.support)
  have g := Intrinsic.vanish_range (inclusionMap J) Topology.IsInducing.subtypeVal p a
  rw [e] at g
  rw [← inclusion_stalk J p a]
  exact g

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
