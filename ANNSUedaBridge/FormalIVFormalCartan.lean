module

public import ANNSUedaBridge.FormalIVCartanA
public import ANNSUedaBridge.FormalIVCartanB

/-! # ANNS IV.2.16. Stein thickenings, generation on stalks and vanishing in all positive degrees -/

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

theorem formal_cartan (h : IsFormal R) (s : SteinSpace (stage R 0)) (k : Coherent M) :
    Cartan.GlobalGeneration M ∧ Cartan.PositiveVanishing M :=
  ⟨(theorem_2_16_ii_A h s k).2,theorem_2_16_ii_B h s k⟩

/-- IV.2.16(ii). The Stein hypothesis is imposed on the reduced space. -/
theorem theorem_2_16_ii (h : IsFormal R) (s : SteinSpace (stage R 0)) :
    (∀ n, SteinSpace (stage R n)) ∧
      ∀ M : Sh R, Coherent M → Cartan.GlobalGeneration M ∧ Cartan.PositiveVanishing M :=
  ⟨Compact.stein_stage h s,fun _ k => formal_cartan h s k⟩

end FormalModules

end ANNS.ChapterIV.SteinLimit
