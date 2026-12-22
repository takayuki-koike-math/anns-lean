module

public import ANNS.ChapterIII.ContractedEnergy

/-! # ANNS III.2.110. Polarization and the variational inequality for a positive curvature form -/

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

open WithFrame.Connection Positivity

set_option backward.defeqAttrib.useBackward true

variable {G R B : Mat n} {γ : Fin n → ℝ}

set_option maxRecDepth 4096

theorem line_pair (R : Mat n) (hv : ofType n q v) (w : Alg n) :
    gram (lineOperator 1 R v) w = ∑ i,∑ j,R i j * gram (ca i v) (ca j w) := by
  have hc (j : Fin n) (t : Alg n) : gram (ea j t) w = gram t (ca j w) :=
    adjoint_create (anti j) _ _
  simp only [line_unit_top R hv,gram_sum,gram_smul,hc]

theorem line_pair_symm (hr : R.IsHermitian) (hv : ofType n q v) (hw : ofType n q w) :
    gram (lineOperator 1 R v) w = gram v (lineOperator 1 R w) := by
  rw [gram_symm v,line_pair R hv,line_pair R hw,map_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul,← gram_symm]
  exact congrArg (· * _) (hr.apply i j).symm

theorem gram_sub (u v w : Alg n) : gram (u-v) w = gram u w - gram v w := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ v,gram_add,gram_smul,neg_one_mul,sub_eq_add_neg]

theorem gram_sub' (u v w : Alg n) : gram u (v-w) = gram u v - gram u w := by
  rw [gram_symm,gram_sub,map_sub,← gram_symm,← gram_symm]

theorem typed_sub (hv : ofType p q v) (hw : ofType p q w) : ofType p q (v-w) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ w]
  exact type_add hv (type_smul _ hw)

theorem variational_bound (hr : R.PosSemidef)
    (hv : ofType n (q+1) v) (hw : ofType n (q+1) w) (he : lineOperator 1 R v = u) :
    gram u w + gram w u ≤ gram u v + gram (lineOperator 1 R w) w := by
  have h := energy_nonneg hr (typed_sub hv hw)
  rw [map_sub,gram_sub,gram_sub',gram_sub',line_pair_symm hr.isHermitian hw hv,he] at h
  apply sub_nonneg.mp
  convert h using 1
  abel

end ANNS.ChapterIII.Bidegree.FiberHodge
