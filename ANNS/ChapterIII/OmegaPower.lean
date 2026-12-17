module

public import ANNS.ChapterIII.TopPower
public import ANNS.ChapterIII.TestWedge
public import ANNS.ChapterIII.OnePositive
public import ANNS.ChapterIII.JetCorrection

/-! # ANNS III.1.25. The divided exterior power of (95) in arbitrary coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

open OneOne

variable {n : ℕ} {A : Mat n}

theorem singleRow_words (i : Fin n) : (singleRow i).row = ![e i] := by
  funext j k
  fin_cases j
  simp [singleRow,Matrix.row,e,Matrix.one_apply,Pi.single_apply,eq_comm]

theorem oneRow (i : Fin n) : (1 : Mat n).row i = e i := by
  ext j
  simp [e,Matrix.row,Matrix.one_apply,Pi.single_apply,eq_comm]

theorem e_conj (i : Fin n) : conj (e i) = e i := by
  ext j
  by_cases h : j = i <;> simp [e,h]

def omegaRow (A : Mat n) (i : Fin n) : Alg n := I • (gen .hol (e i) * gen .anti (A.row i))

theorem omega_rows (A : Mat n) : ppForm singleRow A = ∑ i, omegaRow A i := by
  simp only [ppForm,singleRow_words,pair_single,e_conj,omegaRow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← NormalCoordinates.coordinates_sum (A.row i)]
  simp only [gen, map_sum, map_smul, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

theorem omega_prod (A : Mat n) :
    (List.ofFn (omegaRow A)).prod = A.det • volume n := by
  have h := pair_det (1 : Mat n) ((starRingEnd ℂ).mapMatrix A)
  rw [pair_rows_two,det_one,one_mul,← RingHom.map_det,starRingEnd_self_apply] at h
  have he (j : Fin n) : conj (((starRingEnd ℂ).mapMatrix A).row j) = A.row j := by
    funext k
    exact starRingEnd_self_apply (A j k)
  simp only [oneRow,he] at h
  exact h

theorem omega_power (A : Mat n) :
    ppForm singleRow A ^ n = n.factorial • (A.det • volume n) := by
  have hc : ∀ i j, Commute (omegaRow A i) (omegaRow A j) :=
    fun i j ↦ (((two_commutes .hol _ _ _).mul_right
      (two_commutes .anti _ _ _)).smul_left I).smul_right I
  rw [omega_rows,(power_simple_sum _ hc (fun i ↦ simple_zero _ _ _)).2,omega_prod]

end ANNS.ChapterIII.Bidegree
