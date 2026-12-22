module

public import ANNS.ChapterIII.HighestDegreeWedge
public import ANNS.ChapterIII.DensityDualLefschetz

/-! # ANNS III.2.110. The dual form of the curvature operator in top holomorphic degree -/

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

theorem eh_lower_top (h : ∀ i,0 < γ i) (i : Fin n) (hv : ofType n q v) :
    eh i (lower (diag γ) (dualMap (diag γ) v)) =
      I • dualMap (diag γ) (ca i v) := by
  rw [lower_dual h]
  apply (smul_right_injective (Alg n) (Complex.ofReal_ne_zero.mpr (h i).ne'))
  dsimp only
  rw [← dual_eh,eh_reference_top γ i hv,map_smul,map_smul]

/-- After passage to the dual norm, all dependence on the metric has
moved from the curvature matrix into degree q-1. -/
theorem line_dual (h : ∀ i,0 < γ i) (R : Mat n) (hv : ofType n q v) :
    lineOperator (diag γ) R (dualMap (diag γ) v) =
      ∑ i,∑ j,R i j • ea j (dualMap (diag γ) (ca i v)) := by
  rw [lineOperator,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    wedge_top R (dualMap_type _ hv),map_zero,sub_zero,curvature_wedge]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eh_lower_top h i hv,map_smul,smul_smul (-I),neg_mul,I_mul_I,neg_neg,one_smul]

theorem line_unit_top (R : Mat n) (hv : ofType n q v) :
    lineOperator 1 R v = ∑ i,∑ j,R i j • ea j (ca i v) := by
  have he := line_dual (γ := fun _ ↦ 1) (fun _ ↦ zero_lt_one) R hv
  have hh : diag (fun _ : Fin n ↦ 1) = 1 := by simp [diag]
  simpa only [hh,dualMap_one] using he

theorem line_one_unchanged (h : ∀ i,0 < γ i) (R : Mat n) (hv : ofType n 1 v) :
    lineOperator (diag γ) R (dualMap (diag γ) v) = lineOperator 1 R v := by
  rw [line_dual h R hv,line_unit_top R hv]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dual_top (diag_posDef h) (ca_type i (q := 0) hv)]

end ANNS.ChapterIII.Bidegree.FiberHodge
