module

public import ANNS.ChapterIII.ExteriorMetricPull
public import ANNS.ChapterIII.SmoothExteriorPull

/-! # ANNS III.1, (126). Agreement of the algebra, matrix and alternating representations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 610000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

variable {n p q : ℕ}

open OneOne
variable {m k : ℕ}

open NormalCoordinates

theorem anti_row (A J : Mat n) (i : Fin n) :
    back J (gen .anti (A.row i)) = gen .anti ((A * J.map star).row i) := by
  have h := back_anti J (conj (A.row i))
  rw [starRingEnd_self_apply] at h
  rw [h]
  congr 1
  ext j
  simp [vecMul,dotProduct,Matrix.row,Matrix.mul_apply,map_sum]

theorem omega_back (A J : Mat n) (i : Fin n) :
    back J (omegaRow A i) =
      ∑ j, I • (gen .hol (e j) * gen .anti (J i j • (A * J.map star).row i)) := by
  rw [omegaRow,map_smul,map_mul,anti_row,back_hol,e,single_one_vecMul,gen_sum,
    Finset.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_mul_assoc,gen,map_smul,mul_smul_comm,basisGen,e,Matrix.row]

theorem back_oneOne (A J : Mat n) :
    back J (ppForm singleRow A) = ppForm singleRow (pull A J) := by
  rw [omega_rows,omega_rows,map_sum]
  simp only [omega_back]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have he : (pull A J).row j = ∑ i, J i j • (A * J.map star).row i := by
    ext k
    rw [pull_eq,Matrix.mul_assoc]
    simp only [Matrix.row,Matrix.mul_apply,transpose_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul]
  rw [omegaRow,he]
  simp only [gen,map_sum,Finset.mul_sum,Finset.smul_sum]

theorem realize11_back (a : H n → Mat n) {F : H n → H n} {x : H n}
    (hf : DifferentiableAt ℂ F x) :
    realize11 (back (Jacobian.hol F x) (ppForm singleRow (a (F x)))) =
      (form a (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
  rw [back_oneOne]
  change realize11 (ppForm singleRow (pullMetric a F x)) = _
  rw [realize11_ppForm,form_pull a hf]

end ANNS.ChapterIII.Bidegree
