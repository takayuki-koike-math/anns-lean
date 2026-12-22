module

public import ANNS.ChapterIII.PositiveTestMeasure
public import ANNS.ChapterIII.HessianForms
public import ANNS.ChapterIII.DifferentialC
public import ANNS.ChapterIII.PositiveCurrentCoordinates
public import ANNS.ChapterIII.AffineLeviTrace

/-! # ANNS III.2.82. The matrix of i∂∂̄ on scalar currents and its action on smooth tests. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

open Positivity OneOne Levi Hypersurface Jet MeasureCoefficients TensorProduct Complex
open scoped TensorProduct

variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

def entries (T : Current Ω) : Matrix (Fin n) (Fin n) (Current Ω) :=
  Matrix.of fun i j ↦ partialOp (currentDirection Ω) .hol i (partialOp (currentDirection Ω) .anti j T)

theorem iddbar_current (T : Current Ω) :
    I • onCurrents Ω .hol (onCurrents Ω .anti (T ⊗ₜ[ℂ] 1)) = matrixCurrent singleRow (entries T) := by
  simp only [onCurrents,derivative,derive_simple,map_sum,mul_one,matrixCurrent,entries,Matrix.of_apply,
    singleRow_words,pair_single,e_conj,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [TensorProduct.tmul_smul]
    rfl

theorem ddc_current (T : Current Ω) :
    d (currentDirection Ω) (dc (currentDirection Ω) (T ⊗ₜ[ℂ] 1)) =
      (2 * (Real.pi:ℂ))⁻¹ • matrixCurrent singleRow (entries T) := by
  rw [ddc_currents,← iddbar_current,smul_smul,div_eq_inv_mul]

def mixedTest (i j : Fin n) (φ : Test Ω) : Test Ω :=
  partialOp (TestOp Ω) .hol i (partialOp (TestOp Ω) .anti j φ)

theorem transpose_pair (T : Current Ω) (i j : Fin n) (φ : Test Ω) :
    entries T i j φ = T (mixedTest i j φ) := by
  rw [entries,Matrix.of_apply,partial_comm (current_comm Ω),transposed,transposed,neg_neg]
  rfl

theorem test_hol (φ : Test Ω) (i : Fin n) (x : H n) :
    partialOp (TestOp Ω) .hol i φ x = Wirtinger.D φ x (e i) := by
  change (1/2:ℂ) * (testDirection Ω (e i) φ x +
    -I * testDirection Ω (I • e i) φ x) = _
  rw [testDirection_eq,testDirection_eq,Wirtinger.D]
  ring

theorem test_anti (φ : Test Ω) (i : Fin n) :
    ⇑(partialOp (TestOp Ω) .anti i φ) = fun x ↦ Wirtinger.Db φ x (e i) := by
  funext x
  change (1/2:ℂ) * (testDirection Ω (e i) φ x +
    I * testDirection Ω (I • e i) φ x) = _
  rw [testDirection_eq,testDirection_eq,Wirtinger.Db]
  ring

theorem mixedTest_apply (φ : Test Ω) (i j : Fin n) (x : H n) :
    mixedTest i j φ x = hessian φ x i j := by
  rw [mixedTest,test_hol,test_anti,hessian_apply]

end ANNS.ChapterIII.Plurisubharmonic.Representation
