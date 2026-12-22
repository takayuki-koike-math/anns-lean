module

public import ANNSUedaBridge.FormalIVPushExact
public import ANNSUedaBridge.FormalIVGermsRow

/-! # ANNS IV.2.16. Derived acyclicity under a full-support closed embedding -/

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

theorem push_acyclic (D : DefiningIdeal R) (u : D.support = univ)
    {E : Sh D.object} (a : AcyclicOn E (D.pre U)) :
    AcyclicOn (push D E) U := by
  intro q h
  induction q generalizing E with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    have r := push_short D u (triple_exact E)
    have v := by_flabby (push_flabby D (loose_flabby E)) U
    cases n with
    | zero => exact first r v (lift_residue a)
    | succ n => exact higher r v n (ih (rest_acyclic a) (Nat.succ_pos _))

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
