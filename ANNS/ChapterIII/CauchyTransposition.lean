module

public import ANNS.ChapterIII.CauchyTestIdentities

/-! # ANNS III.2.114. The coordinate primitive on arbitrary distributions -/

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

open Plurisubharmonic.PotentialCurrent

namespace Window

variable (c : Window Ω V)

/-- The minus sign comes from transposition of a first derivative. -/
def onCurrent (i : Fin n) : Current Ω →ₗ[ℂ] Current V :=
  -(ANNS.Distribution.extend (c.onTestCLM i)).toLinearMap

theorem onCurrent_apply (i : Fin n) (T : Current Ω) (ψ : Test V) :
    c.onCurrent i T ψ = -T (c.onTestCLM i ψ) := rfl

theorem current_cancel (i : Fin n) (T : Current Ω) :
    partialOp (currentDirection V) .anti i (c.onCurrent i T) = restrictScalar c.le T := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [transposed,onCurrent_apply,test_cancel,neg_neg]
  rfl

theorem current_commute (hij : i ≠ j) (T : Current Ω) :
    partialOp (currentDirection V) .anti j (c.onCurrent i T) =
      c.onCurrent i (partialOp (currentDirection Ω) .anti j T) := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [transposed,onCurrent_apply,onCurrent_apply,transposed,test_commute c hij]

end Window

end ANNS.ChapterIII.LocalDolbeault
