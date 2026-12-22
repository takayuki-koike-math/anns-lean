module

public import ANNSUedaBridge.FormalClosedTransition

/-! # ANNS IV.2.17. Completeness of a closed quotient from the canonical module cone -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

theorem recover (hc : Adic.Complete (Intrinsic.ideal R) (closedModule J))
    (B : Opens R.space) (s : Full J B) :
    ∃! t : Coherence.Sec (closedModule J) B, expand J B t = s := by
  obtain ⟨t,w,u⟩ := hc.onOpen B (fun n => component J n B s)
    (fun d => component_down J d s)
  refine ⟨t,component_ext J (B:=B) (fun n => (component_expand J n B t).trans (w n)),?_⟩
  intro t' ht'
  apply u t'
  intro n
  exact (component_expand J n B t').symm.trans (congrArg (component J n B) ht')

theorem complete_inherited (hc : Adic.Complete (Intrinsic.ideal R) (closedModule J)) :
    CompleteOn (inherited J) (inherited J).support := by
  intro W
  obtain ⟨B,rfl⟩ := J.pre_surjective W
  exact (Function.bijective_iff_existsUnique (expand J B)).mpr (recover hc B)

/-- IV.2.17 only needs module completeness for the cyclic module j_* O_Y.
No coherence assumption on the ambient structure sheaf is used in this step. -/
theorem formal_of_cyclic (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    (hc : Adic.Complete (Intrinsic.ideal R) (closedModule J)) : Intrinsic.IsFormal J.object :=
  formal_of_sections h hj (complete_inherited hc)

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
