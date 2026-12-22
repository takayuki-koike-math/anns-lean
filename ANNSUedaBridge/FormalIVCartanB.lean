module

public import ANNSUedaBridge.FormalIVFiniteAcyclic
public import ANNSUedaBridge.FormalIVTowerAcyclic
public import ANNSUedaBridge.FormalIVAdicSequence
public import ANNSUedaBridge.FormalIVWholeStein

/-! # ANNS IV.2.16. Cartan B for coherent sheaves on a formal Stein space -/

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

open Vanishing

theorem QuotientSystem.onStein {T : StageSystem R} (a : QuotientSystem T) (h : IsFormal R) :
    OnStein h T where
  vanish u n := killed_acyclic u (a.coherent n) (a.killed n)
  onto u n := a.lift_down u (Nat.le_succ n)

theorem formal_acyclic {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) : AcyclicOn M U := by
  have := iso_compare h k
  exact Vanishing.congr (asIso (ClosedFormal.Adic.compare (ideal R) M))
    (((reductions_quotient h k).onStein h).acyclic u)

/-- IV.2.16(ii), positive degrees of the right-derived functors of global sections. -/
theorem theorem_2_16_ii_B (h : IsFormal R) (s : SteinSpace (stage R 0)) (k : Coherent M) :
    Cartan.PositiveVanishing M :=
  formal_acyclic (Compact.whole h s) k

end FormalModules

end ANNS.ChapterIV.SteinLimit
