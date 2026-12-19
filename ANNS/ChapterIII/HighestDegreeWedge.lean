module

public import ANNS.ChapterIII.HighestDegreeSlots

/-! # ANNS III.2.110. Curvature multiplication in terms of pairs of creation operators -/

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

theorem curvature_row (R : Mat n) (i : Fin n) (v : Alg n) :
    omegaRow R i * v = ∑ j, R i j • ((-I) • ea j (eh i v)) := by
  rw [omegaRow,gen_sum .anti,Finset.mul_sum,Finset.smul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_comm,mul_assoc]
  change R i j • (I • (basisGen .hol i * (basisGen .anti j * v))) = _
  rw [← ea_mul,← eh_mul]
  rw [eh_ea,smul_neg,neg_smul]

theorem curvature_wedge (R : Mat n) (v : Alg n) :
    wedgeOp R v = ∑ i,∑ j,R i j • ((-I) • ea j (eh i v)) := by
  rw [wedgeOp_apply,omega_rows,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ curvature_row R i v

theorem wedge_top (R : Mat n) (hv : ofType n q v) : wedgeOp R v = 0 := by
  simp only [curvature_wedge,eh_top _ hv,map_zero,smul_zero,Finset.sum_const_zero]

theorem dual_eh (γ : Fin n → ℝ) (i : Fin n) (v : Alg n) :
    dualMap (diag γ) (eh i v) = (γ i : ℂ) • eh i (dualMap (diag γ) v) := by
  have he : back (diag γ) (basisGen .hol i) = (γ i : ℂ) • basisGen .hol i := by
    change back _ (gen .hol (e i)) = (γ i : ℂ) • gen .hol (e i)
    rw [gen,back,ExteriorAlgebra.map_apply_ι,cotangent_hol,e,single_one_vecMul,
      diag_row,map_smul,map_smul]
    rfl
  rw [dualMap_apply,dualMap_apply,diag_transpose,eh_mul,eh_mul,map_mul,he,
    smul_mul_assoc,mul_smul_comm,smul_comm]

end ANNS.ChapterIII.Bidegree.FiberHodge
