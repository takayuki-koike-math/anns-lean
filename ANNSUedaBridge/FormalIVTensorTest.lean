module

public import ANNSUedaBridge.FormalIVAdicCorrespondence
public import ANNSUedaBridge.FormalIVTensorFibres

/-! # ANNS IV.2.16. Recognizing the base change condition on ordinary tensor products of stalks -/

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

namespace AnalyticFamily
variable (E : AnalyticFamily R)

abbrev tensorAt (d : n ≤ m) (x : (stage R n).space) :=
  Fibre.change (relative R d) x (M := E.obj m) (N := E.obj n) (E.tensorMap d)

theorem tensorAt_iff (d : n ≤ m) :
    (∀ x : (stage R n).space, Bijective (E.tensorAt d x)) ↔ IsIso (E.tensorMap d) :=
  Fibre.bijective_iff (relative R d) (M := E.obj m) (N := E.obj n) (E.tensorMap d)

theorem tensor_stalk_iff :
    E.TensorCompatible ↔ ∀ {i j} (d : i ≤ j) (x : (stage R i).space),
      Bijective (E.tensorAt d x) :=
  ⟨fun b _ _ d => (E.tensorAt_iff d).mpr (b d),fun t _ _ d => (E.tensorAt_iff d).mp (t d)⟩

theorem of_tensorAt (h : IsFormal R) (k : ∀ n, Coherent (E.obj n))
    (b : ∀ {i j} (d : i ≤ j) (x : (stage R i).space), Bijective (E.tensorAt d x)) :
    E.Recovered :=
  theorem_2_16_i_converse h E k (E.tensor_stalk_iff.mpr b)

end AnalyticFamily

end FormalModules

end ANNS.ChapterIV.SteinLimit
