module

public import ANNSUedaBridge.FormalIVReductionMaps
public import ANNSUedaBridge.FormalIVTensorTransition

/-! # ANNS IV.2.16. Theorem IV.2.16(i) in both directions with base change between finite levels -/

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

theorem theorem_2_16_i_converse (h : IsFormal R) (E : AnalyticFamily R)
    (k : ∀ n, Coherent (E.obj n)) (b : E.TensorCompatible) :
    E.Recovered :=
  E.effective h k (E.tensor_iff.mp b)

theorem analyticFamily_tensor (M : Sh R) : (analyticFamily M).TensorCompatible :=
  (analyticFamily M).tensor_iff.mpr (analyticFamily_changes M)

/-- IV.2.16(i). The transition maps are tested after extension of scalars
along the inclusion of the lower thickening into the upper one. -/
theorem theorem_2_16_i (h : IsFormal R) :
    (∀ M : Sh R, Coherent M → (∀ n, Coherent (onStage M n)) ∧
      (analyticFamily M).TensorCompatible ∧ IsIso (analyticCompare M)) ∧
    (∀ E : AnalyticFamily R, (∀ n, Coherent (E.obj n)) → E.TensorCompatible →
      Coherent (limit E.system) ∧ (∀ n, IsIso (E.comparison n)) ∧
        ∃ e : reductions (limit E.system) ≅ E.system,
          ∀ n, projection (limit E.system) n ≫ e.hom.app (op n) = E.project n) :=
  ⟨fun M k => ⟨stage_coherent h k,analyticFamily_tensor M,analytic_complete h k⟩,
    theorem_2_16_i_converse h⟩

end FormalModules

end ANNS.ChapterIV.SteinLimit
