module

public import ANNS.ChapterIII.MixedWedgeSymbol

/-! # ANNS III.2.107. Exact exterior energy identity with no restriction on the bundle metric -/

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

theorem gram_symbol (t : Side) (a : H n) (v w : Alg n) :
    gram (symbolPlus t a v) (symbolPlus t a w) +
    gram (symbolMinus t a v) (symbolMinus t a w) =
      ((∑ i, ‖a i‖^2 : ℝ) : ℂ) * gram v w := by
  rw [← (adjoint_symbol t a).symm,← adjoint_symbol t a,← gram_add,
    symbol_anticommute,← Complex.coe_smul,gram_smul]

theorem symbol_energy (t : Side) (a : H n) (M : Mat r) (v : Coeff n r) :
    fiber (1 : Mat n) M (symbolPlus t a ∘ v) (symbolPlus t a ∘ v) +
    fiber (1 : Mat n) M (symbolMinus t a ∘ v) (symbolMinus t a ∘ v) =
      ((∑ i, ‖a i‖^2 : ℝ) : ℂ) * fiber 1 M v v := by
  simp only [fiber,metricGram_one,Function.comp_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add,gram_symbol,mul_left_comm]

theorem symbol_energy_le (t : Side) (a : H n) {M : Mat r} (hm : M.PosDef)
    (v : Coeff n r) :
    (fiber (1 : Mat n) M (symbolPlus t a ∘ v) (symbolPlus t a ∘ v)).re ≤
      (∑ i, ‖a i‖^2) * (fiber 1 M v v).re := by
  have he := congrArg Complex.re (symbol_energy t a M v)
  rw [Complex.add_re,Complex.re_ofReal_mul] at he
  rw [← he]
  exact le_add_of_nonneg_right
    (Complex.nonneg_iff.mp (fiber_nonneg Matrix.PosDef.one hm _)).1

theorem fiber_normal {A B : Mat n} (e : pull A B = 1) (M : Mat r) (v w : Coeff n r) :
    fiber A M v w = fiber 1 M (back B ∘ v) (back B ∘ w) := by
  simp only [fiber,metricGram_one,Function.comp_apply,normal_gram e]

end ANNS.ChapterIII.Bidegree.FiberHodge
