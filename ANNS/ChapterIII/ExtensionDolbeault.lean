module

public import ANNS.ChapterIII.TestExtensionMap

/-! # ANNS III.2.100. Both test-form derivatives commute with extension from a smaller domain -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

open PotentialCurrent

theorem extend_direction (hi : U ≤ V) (v : H n) (φ : Test U) :
    (TestFunction.monoCLM ℂ (testDirection U v φ) : Test V) =
      testDirection V v (TestFunction.monoCLM ℂ φ) := by
  apply TestFunction.ext
  intro y
  rw [extend_eq hi,testDirection_eq,testDirection_eq,extend_eq hi]

theorem extend_partial (hi : U ≤ V) (s : Side) (i : Fin n) (φ : Test U) :
    (TestFunction.monoCLM ℂ (partialOp (TestOp U) s i φ) : Test V) =
      partialOp (TestOp V) s i (TestFunction.monoCLM ℂ φ) := by
  rw [partialOp_apply,map_smul,map_add,map_smul,partialOp_apply]
  simp only [TestOp,ContinuousLinearMap.coe_coe,extend_direction hi]

theorem push_derivative (hi : U ≤ V) (s : Side) (η : Field (Test U) n) :
    push hi (onTests U s η) = onTests V s (push hi η) := by
  induction η using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul φ w =>
    simp only [onTests,derivative,derive_simple,push,TensorProduct.map_tmul,
      LinearMap.id_apply,map_sum,ContinuousLinearMap.coe_coe,extend_partial hi]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
