module

public import ANNSUedaBridge.FormalIVQuotientTower
public import ANNSUedaBridge.FormalIVSimultaneous

/-! # ANNS IV.2.16. Propagation of acyclicity and successive surjectivity to the tower of cokernels -/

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

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

namespace Vanishing

open Sequence

structure OnStein (h : IsFormal R) (T : StageSystem R) : Prop where
  vanish : ∀ {B : Opens R.space}, Compact.Simultaneous h B → ∀ n, AcyclicOn (term T n) B
  onto : ∀ {B : Opens R.space}, Compact.Simultaneous h B →
    ∀ n, Surjective ((down T (Nat.le_succ n)).val.app (op B))

namespace OnStein
variable {h : IsFormal R} {T : StageSystem R} (a : OnStein h T)
include a

theorem epi (n : ℕ) : Epi (down T (Nat.le_succ n)) := by
  apply Oka.Transfer.epi_of_lifts
  intro B t y b
  obtain ⟨A,i,v,u⟩ := Compact.simultaneous_basis h b
  obtain ⟨s,e⟩ := a.onto u n (Coherence.cut _ i t)
  exact ⟨A,i,v,s,e⟩

theorem descend : OnStein h (residual T) where
  vanish u n := rest_acyclic (a.vanish u n)
  onto := by
    intro B u n t
    have := a.epi n
    obtain ⟨s,b⟩ := lift_residue (a.vanish u n) t
    obtain ⟨y,e⟩ := loose_onto (down T (Nat.le_succ n)) B s
    refine ⟨(residue (term T (n+1))).val.app (op B) y,?_⟩
    exact (residue_apply (down T (Nat.le_succ n)) y).symm.trans
      ((congrArg ((residue (term T n)).val.app (op B)) e).trans b)

end OnStein

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
