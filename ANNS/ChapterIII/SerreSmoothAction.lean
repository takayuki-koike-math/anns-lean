module

public import ANNS.ChapterIII.SerreCurrentCohomology

/-! # ANNS III.2.132. The exact chart integral of the current associated to a smooth column -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1970000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise

open MeasureTheory OneOne Bidegree.WithFrame.Connection Bidegree.FiberHodge
variable {n : ℕ} {Ω : Opens (H n)}

theorem smooth_action_integral (v : Local Ω) (η : Tests Ω) :
    IntegrableOn (fun z => density n (evaluate Ω z (v * (show Local Ω from includeForm Ω η)))) (Ω : Set (H n)) ∧
    action Ω (asCurrent Ω v) η =
      ∫ z in (Ω : Set (H n)), density n (evaluate Ω z (v * (show Local Ω from includeForm Ω η))) := by
  induction v using TensorProduct.inductionOn with
  | tmul a w =>
    have he : EqOn (fun z => a.val z * (topTest w η) z)
        (fun z => density n (evaluate Ω z ((show Local Ω from a ⊗ₜ[ℂ] w) * (show Local Ω from includeForm Ω η)))) (Ω : Set (H n)) := by
      intro z hz
      dsimp only
      rw [topTest_apply _ _ hz,wedge_eval,evaluate_basic,smul_mul_assoc,map_smul,smul_eq_mul]
    constructor
    · exact (Bidegree.regular_integrable MeasureTheory.volume (coefficient_integrable a)
        (topTest w η)).integrableOn.congr_fun he Ω.isOpen.measurableSet
    change action Ω (smoothDistr Ω a ⊗ₜ[ℂ] w) η = _
    rw [action_pure,smoothDistr_integral]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet he
  | add u v hu hv =>
    simp only [add_mul,map_add,LinearMap.add_apply]
    exact ⟨hu.1.add hv.1,by rw [hu.2,hv.2,integral_add hu.1 hv.1]⟩

end ANNS.ChapterIII.SupportDuality
