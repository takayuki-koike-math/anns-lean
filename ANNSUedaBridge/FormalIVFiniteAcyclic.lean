module

public import ANNSUedaBridge.FormalIVPushAcyclic
public import ANNSUedaBridge.FormalIVAnalyticAcyclic
public import ANNSUedaBridge.FormalIVLiftSequence

/-! # ANNS IV.2.16. Cartan B for all coherent modules killed by a power of the defining ideal -/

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

theorem killed_acyclic {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (v : Killed M n) : AcyclicOn M U := by
  have := v.toStage_iso
  apply Vanishing.congr (asIso (toStage M n))
  exact push_acyclic (thick (ideal R) n) (support_stage R n) (U := U)
    (analytic (h.finite n) (u n) (stage_coherent h k n))

theorem level_acyclic {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (n : ℕ) : AcyclicOn (level M n) U :=
  killed_acyclic u (level_coherent h k n) (level_killed h k.1 n)

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
