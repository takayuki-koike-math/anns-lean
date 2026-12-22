module

public import ANNS.ChapterIII.HodgeRealSymbol

/-! # ANNS III.2.120. Metric dual of a real covector and the exact factor one half -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open Matrix

open WithFrame.Connection

open Wirtinger
variable {φ : H n → ℝ} {z : H n} {G B : Mat n}

def sharp (B : Mat n) (φ : H n → ℝ) (z : H n) : H n :=
  B *ᵥ conj (dualD B φ z)

theorem sharp_spec (e : pull G B = 1) (hd : DifferentiableAt ℝ φ z) (w : H n) :
    fderiv ℝ φ z w = OneOne.g G w (sharp B φ z) := by
  have he : B *ᵥ (B⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec,mul_nonsing_inv B ((isUnit_iff_isUnit_det _).mp
      (isUnit_of_pull_one e)),one_mulVec]
  rw [← he,linear_real hd,dualD_expand,sharp,g_eq,← h_pull,e,h_matrix,one_mulVec,dotProduct]
  simp

theorem sharp_norm (e : pull G B = 1) (φ : H n → ℝ) (z : H n) :
    ∑ i, ‖dualSide .anti B φ z i‖^2 =
      OneOne.g G (sharp B φ z) (sharp B φ z) / 2 := by
  have he (i : Fin n) : ‖dualSide .anti B φ z i‖ = ‖dualD B φ z i‖ := Complex.norm_conj _
  simp only [he,sharp,dualD_norm e]
  ring

theorem laplace_metric_symbol (e : pull G B = 1) (φ : H n → ℝ) (z : H n) (v : Alg n) :
    metricHodge G (symbolPlus .hol (dualSide .hol 1 φ z)
      (metricHodge G (symbolPlus .anti (dualSide .anti 1 φ z) v))) +
    symbolPlus .anti (dualSide .anti 1 φ z)
      (metricHodge G (symbolPlus .hol (dualSide .hol 1 φ z) (metricHodge G v))) =
      (-(OneOne.g G (sharp B φ z) (sharp B φ z) / 2)) • v := by
  rw [laplace_symbol e,sharp_norm e]

end ANNS.ChapterIII.Bidegree.FiberHodge
