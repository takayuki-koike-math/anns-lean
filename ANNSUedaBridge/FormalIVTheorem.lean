module

public import ANNSUedaBridge.FormalIVFormalCartan
public import ANNSUedaBridge.FormalIVTensorTest

/-! # ANNS IV.2.16. Theorem IV.2.16 for a formal complex space -/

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

/-- Both directions of IV.2.16(i) and both Cartan assertions IV.2.16(ii).
The sheaves at finite order are modules over the analytic thickenings.
Their limit uses the direct images along the canonical embeddings. -/
theorem theorem_2_16 (h : IsFormal R) :
    ((∀ M : Sh R, Coherent M → (∀ n, Coherent (onStage M n)) ∧
        (analyticFamily M).TensorCompatible ∧ IsIso (analyticCompare M)) ∧
      (∀ E : AnalyticFamily R, (∀ n, Coherent (E.obj n)) → E.TensorCompatible →
        Coherent (limit E.system) ∧ (∀ n, IsIso (E.comparison n)) ∧
          ∃ e : reductions (limit E.system) ≅ E.system,
            ∀ n, projection (limit E.system) n ≫ e.hom.app (op n) = E.project n)) ∧
    (SteinSpace (stage R 0) → (∀ n, SteinSpace (stage R n)) ∧
      ∀ M : Sh R, Coherent M → Cartan.GlobalGeneration M ∧ Cartan.PositiveVanishing M) :=
  ⟨theorem_2_16_i h,theorem_2_16_ii h⟩

end FormalModules

end ANNS.ChapterIV.SteinLimit
