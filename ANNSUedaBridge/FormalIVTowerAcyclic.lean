module

public import ANNSUedaBridge.FormalIVLiftResidueLimit
public import ANNSUedaBridge.FormalIVLimitFlabby

/-! # ANNS IV.2.16. Acyclicity of a tower limit by dimension shifting -/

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

theorem OnStein.acyclic {h : IsFormal R} {T : StageSystem R}
    (a : OnStein h T) (u : Compact.Simultaneous h U) : AcyclicOn (limit T) U := by
  intro q b
  induction q generalizing T with
  | zero => exact (Nat.not_lt_zero _ b).elim
  | succ n ih =>
    have v := by_flabby (flabby_limit T) U
    cases n with
    | zero => exact first a.exact v (a.lift_release u)
    | succ n => exact higher a.exact v n (ih a.descend (Nat.succ_pos _))

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
