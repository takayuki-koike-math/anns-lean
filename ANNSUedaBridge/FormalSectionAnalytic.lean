module

public import ANNSUedaBridge.FormalSectionRefine
public import ANNSUedaBridge.FormalPrincipleLine

/-! # ANNS IV.6.15, arbitrary dimension. Existence of a frame is equivalent to existence of a completed frame -/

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

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

open Refinement

theorem to_section (q : P.TrivialNear Z) : Nonempty (Section P Z) := by
  obtain ⟨K,D,j,a,c,e,h,r⟩ := q
  refine ⟨iSup D,fun x hx => Opens.mem_iSup.mpr (c x hx),express P D j a,
    fun i x hx hi => (valid e h r i hi hx).1,fun i x hx hi => (valid e h r i hi hx).2,?_⟩
  intro i l x hx hi hl
  obtain ⟨k,hk⟩ := Opens.mem_iSup.mp hx
  rw [formula e r i k hi hk,formula e r l k hl hk,← mul_assoc,P.law i l _ x hi hl (e _ hk)]

theorem to_completion (q : P.TrivialNear J.support) : Nonempty (P.Completed J) := by
  obtain ⟨s⟩ := to_section q
  exact ⟨s.complete⟩

theorem trivial_iff (t : FPLB J) (h : P.Covers J.support) :
    P.TrivialNear J.support ↔ Nonempty (P.Completed J) :=
  ⟨to_completion,fun ⟨u⟩ => t P h u⟩

end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
