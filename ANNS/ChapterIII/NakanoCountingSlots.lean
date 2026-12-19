module

public import ANNS.ChapterIII.CanonicalBlade
public import ANNS.ChapterIII.NakanoFiberOperator

/-! # ANNS III.2.109. The two occupation projections and their diagonal curvature weights (Appendix p.903) -/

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

set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true

def diag (γ : Fin n → ℝ) : Mat n := diagonal (fun i ↦ (γ i : ℂ))

def lineOperator (G R : Mat n) : Module.End ℂ (Alg n) :=
  wedgeOp R * lower G - lower G * wedgeOp R

theorem lineOperator_apply (G R : Mat n) (v : Alg n) :
    lineOperator G R v =
      ppForm singleRow R * lower G v - lower G (ppForm singleRow R * v) := by
  simp only [lineOperator,LinearMap.sub_apply,mul_apply_eq_comp,wedgeOp_apply]

theorem diag_row (γ : Fin n → ℝ) (i : Fin n) : (diag γ).row i = (γ i : ℂ) • e i := by
  ext j
  by_cases h : i = j
  · subst j
    simp [diag,e,Matrix.row]
  simp [diag,e,Matrix.row,diagonal_apply_ne _ h,Ne.symm h]

theorem omega_diag (γ : Fin n → ℝ) (v : Alg n) :
    ppForm singleRow (diag γ) * v = ∑ i, (γ i : ℂ) • (I • eh i (ea i v)) := by
  rw [omega_rows,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : gen .anti ((γ i : ℂ) • e i) = (γ i : ℂ) • gen .anti (e i) := by
    rw [gen,map_smul,map_smul]
    rfl
  rw [omegaRow,diag_row,hs,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    mul_assoc,smul_comm]
  simp only [eh,ea,hol,anti,create_apply,covector_hol,covector_anti]
  rfl

theorem lineOperator_diag (γ : Fin n → ℝ) (v : Alg n) :
    lineOperator 1 (diag γ) v =
      ∑ i,(γ i : ℂ) • (eh i (ch i v) + ea i (ca i v) - v) := by
  rw [lineOperator_apply,lower_one,lower_one,omega_diag,omega_diag,map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,map_smul,count_slot,← smul_sub]
  congr 1
  abel

theorem occupation (i : Fin (n+n)) (S : Idx n) :
    create i (insertAt i (blade S)) = if i ∈ S then blade S else 0 := by
  by_cases h : i ∈ S
  · have he := insert_letter i i (blade S)
    rw [repeated h,map_zero,ite_eq_left rfl,eq_comm,sub_eq_zero] at he
    rw [ite_eq_left h,create_apply,← he]
  rw [drop_absent h,map_zero,ite_eq_right h]

end ANNS.ChapterIII.Bidegree.FiberHodge
