module

public import ANNS.ChapterIII.SliceWindows
public import ANNS.ChapterIII.SliceContinuity
public import ANNS.ChapterIII.RestrictCoefficientCurrent

/-! # ANNS III.2.114. Continuity in the test-function topology of the transposed Cauchy map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

namespace Window

variable (c : Window Ω V)

def onTest (i : Fin n) (ψ : Test V) : Test Ω where
  toFun z := c.χ z * solveOne i ψ z
  contDiff' := c.χ.contDiff.mul (solveOne_smooth i ψ.contDiff ψ.hasCompactSupport)
  hasCompactSupport' := HasCompactSupport.mul_right (f' := solveOne i ψ) c.χ.hasCompactSupport
  tsupport_subset' := (tsupport_mul_subset_left).trans c.χ.tsupport_subset

theorem onTest_apply (i : Fin n) (ψ : Test V) (z : H n) :
    c.onTest i ψ z = c.χ z * solveOne i ψ z := rfl

def onTestLinear (i : Fin n) : Test V →ₗ[ℂ] Test Ω where
  toFun := c.onTest i
  map_add' ψ φ := by
    ext z
    change c.χ z * solveOne i ((ψ : H n → ℂ) + φ) z =
      c.χ z * solveOne i ψ z + c.χ z * solveOne i φ z
    rw [solveOne_add i ψ.contDiff ψ.hasCompactSupport φ.contDiff φ.hasCompactSupport,mul_add]
  map_smul' t ψ := by
    ext z
    change c.χ z * solveOne i (t • (ψ : H n → ℂ)) z = t * (c.χ z * solveOne i ψ z)
    rw [solveOne_smul,mul_left_comm]

def onTestCLM (i : Fin n) : Test V →L[ℂ] Test Ω where
  toLinearMap := c.onTestLinear i
  cont := by
    apply ANNS.VectorTestFunctions.continuous_of_fixedSupport
    · intro K hK
      refine ⟨⟨tsupport c.χ,c.χ.hasCompactSupport⟩,c.χ.tsupport_subset,fun φ ↦ ?_⟩
      exact tsupport_mul_subset_left
    · intro K hK z
      exact continuous_const.mul (solveOne_continuous i K z)

end Window

end ANNS.ChapterIII.LocalDolbeault
