module

public import ANNS.ChapterIII.OmegaPower

/-! # ANNS III.1.25. The positive orientation in real and complex coordinates -/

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

variable {n p : ℕ} {A : Mat n}

def dx (i : Fin n) : Alg n := (1/2:ℂ) • (gen .hol (e i) + gen .anti (e i))

def dy (i : Fin n) : Alg n := (-I/2) • (gen .hol (e i) - gen .anti (e i))

theorem dw (i : Fin n) :
    dx i + I • dy i = gen .hol (e i) ∧ dx i - I • dy i = gen .anti (e i) := by
  unfold dx dy
  rw [smul_smul,← mul_div_assoc,mul_neg,I_mul_I,neg_neg]
  constructor <;> module

theorem area (i : Fin n) : omegaRow 1 i = (2:ℂ) • (dx i * dy i) := by
  have hh : gen .hol (e i) * gen .hol (e i) = 0 := ι_sq_zero _
  have ha : gen .anti (e i) * gen .anti (e i) = 0 := ι_sq_zero _
  rw [omegaRow,oneRow,dx,dy,smul_mul_assoc,mul_smul_comm,
    add_mul,mul_sub,mul_sub,hh,ha,eq_neg_of_add_eq_zero_left (gen_swap .anti .hol _ _)]
  module

theorem scale_prod (c : ℂ) (f : Fin p → Alg n) :
    (List.ofFn fun i ↦ c • f i).prod = c^p • (List.ofFn f).prod := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f := f),List.prod_cons,List.prod_cons,
      ih (fun i ↦ f i.succ),smul_mul_assoc,mul_smul_comm,smul_smul,← pow_succ']

def orientedVolume (n : ℕ) : Alg n := (List.ofFn (fun i : Fin n ↦ dx i * dy i)).prod

theorem volume_real (n : ℕ) : volume n = (2:ℂ)^n • orientedVolume n := by
  have hv := omega_prod (1 : Mat n)
  rw [Matrix.det_one,one_smul] at hv
  rw [← hv, funext (area (n := n)),scale_prod]
  rfl

end ANNS.ChapterIII.Bidegree
