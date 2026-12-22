module

public import ANNSUedaBridge.FormalIVStageTransport

/-! # ANNS IV.2.14–16. The same open set is Stein on every finite thickening -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic


open ValueTransport JetStage Oka.Grauert

/-- Each stage has the inverse image of U under its canonical embedding. -/
def Simultaneous (h : IsFormal R) (U : Opens R.space) : Prop :=
  ∀ n, SteinOpen (ThickModel.functions (h.finite n)) ((thick (ideal R) n).pre U)

theorem simultaneous (h : IsFormal R) {m : ℕ}
    (s : SteinOpen (ThickModel.functions (h.finite m)) ((thick (ideal R) m).pre U)) :
    Simultaneous h U := by
  intro n
  let _ : T2Space (thick (ideal R) n).base := (h.finite n).hausdorff
  exact stein_open (e := through R n m) (pulls h n m) (pulls h m n)
    (U := (thick (ideal R) n).pre U) (V := (thick (ideal R) m).pre U) (fun _ => Iff.rfl) s

theorem simultaneous_basis (h : IsFormal R) (u : x ∈ U) :
    ∃ V : Opens R.space, V ≤ U ∧ x ∈ V ∧ Simultaneous h V := by
  obtain ⟨W,i,v,s⟩ := ThickModel.atlas (h.finite 0) (place R 0 x) ((thick (ideal R) 0).pre U) u
  refine ⟨upOpen R 0 W,fun z hz => i (show place R 0 z ∈ W from hz),v,?_⟩
  exact simultaneous (m := 0) h s

end Compact

end ANNS.ChapterIV.SteinLimit
