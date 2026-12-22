module

public import ANNSUedaBridge.ClosedSteinCommon
public import ANNSUedaBridge.FormalIVSimultaneous

/-! # ANNS IV.2.17. Using the simultaneous Stein neighbourhood theorem -/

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

/-- The simultaneous Stein neighbourhood theorem from the IV.2.14–16
development, used with the same inverse images of opens. -/
theorem common_stein (h : Intrinsic.IsFormal R) : CommonStein h := by
  intro x B b
  obtain ⟨V,i,v,t⟩ := ANNS.ChapterIV.SteinLimit.Compact.simultaneous_basis (U:=B) (x:=x) h b
  exact ⟨V,v,i,t⟩

theorem formal_of_stalks (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    (hn : ∀ x ∈ J.support, IsNoetherianRing (LocalRing R x)) : Intrinsic.IsFormal J.object :=
  closed_of_common h hj hn (common_stein h)

/-- Lifts of a formal section on an open cover of X, before using
any information on the Noetherianity of formal stalks. -/
theorem local_lift (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    (t : Full J B) (x : R.space) (hx : x ∈ B) :
    ∃ (A : Opens R.space) (i : A ≤ B), x ∈ A ∧
      ∃ f : Coherence.Sec (scalars R) A,
        expand J A ((project J).val.app (op A) f) = restrict J i t := by
  obtain ⟨D,hD,r,s,g⟩ := J.finite_iff.mp hj x
  obtain ⟨A,hA,i,b⟩ := common_stein h x (D ⊓ B) ⟨hD,hx⟩
  have q : A ≤ D := i.trans inf_le_left
  have w : A ≤ B := i.trans inf_le_right
  exact ⟨A,w,hA,ambient_lift h hj (gen_cut (J:=J) (B:=D) (s:=s) g q) b (restrict J w t)⟩


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
