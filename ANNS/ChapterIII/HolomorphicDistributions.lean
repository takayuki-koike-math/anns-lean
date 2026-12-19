module

public import ANNS.ChapterIII.ScaleDistributions

/-! # ANNS III.2.114. Commutation with holomorphic multipliers on distribution coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

theorem testField_partial {a : Scalar Ω} (ha : AnalyticOnNhd ℂ a.val Ω)
    (i : Fin n) (φ : Test Ω) :
    partialOp (TestOp Ω) .anti i (scaleTest a φ) =
      scaleTest a (partialOp (TestOp Ω) .anti i φ) := by
  apply TestFunction.ext
  intro z
  by_cases hz : z ∈ Ω
  · rw [Frame.test_anti,scaleTest_apply,Frame.test_anti,
      show ⇑(scaleTest a φ) = fun w ↦ a.val w * φ w from funext (scaleTest_apply _ _),
      Levi.Db_mul (scalar_diff a hz) (φ.contDiff.differentiable (by simp) z),
      Db_holomorphic (ha z hz).differentiableAt,zero_mul,zero_add]
  · rw [TestFunction.zero_on_compl _ hz,TestFunction.zero_on_compl _ hz]

theorem scaleDistr_partial {a : Scalar Ω} (ha : AnalyticOnNhd ℂ a.val Ω)
    (i : Fin n) (T : Current Ω) :
    partialOp (currentDirection Ω) .anti i (scaleDistr a T) =
      scaleDistr a (partialOp (currentDirection Ω) .anti i T) := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [transposed]
  change -T (scaleTest a _) = (partialOp (currentDirection Ω) .anti i T) (scaleTest a ψ)
  rw [transposed,testField_partial ha]

theorem currentField_commutes {a : Scalar Ω} (ha : AnalyticOnNhd ℂ a.val Ω)
    (S : Field (Current Ω) n) :
    onCurrents Ω .anti (currentField a S) = currentField a (onCurrents Ω .anti S) := by
  induction S using TensorProduct.inductionOn with
  | tmul T v => simp only [currentField,onCurrents,derivative,TensorProduct.map_tmul,
      LinearMap.id_apply,derive_simple,map_sum,scaleDistr_partial ha]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

end ANNS.ChapterIII.LocalDolbeault
