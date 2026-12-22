module

public import ANNSUedaBridge.ClosedSteinAmbient

/-! # ANNS IV.2.17. Formal closed subspaces via simultaneous Stein opens -/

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

/-- Stein opens in the underlying space, simultaneously at all orders. -/
def CommonStein (h : Intrinsic.IsFormal R) : Prop :=
  ∀ (x : R.space) (B : Opens R.space), x ∈ B →
    ∃ A : Opens R.space, x ∈ A ∧ A ≤ B ∧ ∀ n, SteinAt h A n

theorem complete_closed (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    (hn : ∀ x ∈ J.support, IsNoetherianRing (LocalRing R x))
    (hs : CommonStein h) : CompleteOn (inherited J) (inherited J).support := by
  apply complete_on_basis
  intro p W hp
  obtain ⟨B,rfl⟩ := J.pre_surjective W
  obtain ⟨D,hD,r,s,g⟩ := J.finite_iff.mp hj (show J.base from p).val
  obtain ⟨A,hA,i,t⟩ := hs (show J.base from p).val (D ⊓ B) ⟨hD,hp⟩
  have q : A ≤ D := i.trans inf_le_left
  have b : A ≤ B := i.trans inf_le_right
  exact ⟨J.pre A,hA,(fun _ y => b y),expand_injective J hn A,
    expand_surjective h hj (gen_cut (J:=J) (B:=D) (s:=s) g q) t⟩

theorem closed_of_common (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    (hn : ∀ x ∈ J.support, IsNoetherianRing (LocalRing R x))
    (hs : CommonStein h) : Intrinsic.IsFormal J.object :=
  formal_of_sections h hj (complete_closed h hj hn hs)


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
