module

public import ANNS.ChapterIII.RealSymbolEstimate
public import ANNS.ChapterIII.HodgeLetterSign

/-! # ANNS III.2.120. The second order symbol in a unitary coframe -/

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

theorem hodge_symbol (a : H n) (v : Alg n) :
    hodge n (symbolPlus .hol a (hodge n v)) = -symbolMinus .anti (conj a) v := by
  simp only [symbolPlus,symbolMinus,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change a i • hodge n (eh i (hodge n v)) = -(conj (conj (a i)) • ca i v)
  rw [hodge_eh,starRingEnd_self_apply,smul_neg]

theorem normal_adjoint_symbol (e : pull G B = 1) (φ : H n → ℝ) (z : H n) (v : Alg n) :
    back B (metricHodge G (symbolPlus .hol (dualSide .hol 1 φ z) (metricHodge G v))) =
      -symbolMinus .anti (dualSide .anti B φ z) (back B v) := by
  rw [normal_star e,back_symbol,normal_star e]
  exact hodge_symbol _ _

theorem laplace_symbol (e : pull G B = 1) (φ : H n → ℝ) (z : H n) (v : Alg n) :
    metricHodge G (symbolPlus .hol (dualSide .hol 1 φ z)
      (metricHodge G (symbolPlus .anti (dualSide .anti 1 φ z) v))) +
    symbolPlus .anti (dualSide .anti 1 φ z)
      (metricHodge G (symbolPlus .hol (dualSide .hol 1 φ z) (metricHodge G v))) =
      -(∑ i, (‖dualSide .anti B φ z i‖^2 : ℝ)) • v := by
  apply back_injective (isUnit_of_pull_one e)
  rw [map_add,normal_adjoint_symbol e,back_symbol,back_symbol,
    normal_adjoint_symbol e,map_neg,← neg_add,symbol_anticommute,neg_smul]
  rw [map_neg,← Complex.coe_smul _ v,map_smul,Complex.coe_smul]

theorem real_symbol_positive (hB : IsUnit B) (hd : DifferentiableAt ℝ φ z)
    (hne : fderiv ℝ φ z ≠ 0) : 0 < ∑ i, ‖dualSide .anti B φ z i‖^2 := by
  by_contra! hc
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun (i : Fin n) _ ↦ sq_nonneg ‖dualSide .anti B φ z i‖)).mp
      (le_antisymm hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hd0 (i : Fin n) : dualD B φ z i = 0 := by
    have hi := hz i (Finset.mem_univ _)
    change ‖conj (dualD B φ z i)‖^2 = 0 at hi
    simpa using hi
  apply hne
  ext v
  have hsur : B *ᵥ (B⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec,mul_nonsing_inv B ((isUnit_iff_isUnit_det _).mp hB),one_mulVec]
  rw [← hsur]
  rw [linear_real hd,dualD_expand]
  simp [hd0]

end ANNS.ChapterIII.Bidegree.FiberHodge
