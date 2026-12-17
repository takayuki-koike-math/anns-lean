module

public import ANNS.ChapterIII.CovectorPull
public import ANNS.ChapterIII.StrongPositive
public import ANNS.ChapterIII.BiholomorphicDifferential

/-! # ANNS III.1, pp.373–374. Volume, semipositivity and reality under chart changes -/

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

theorem back_test (J : Matrix (Fin n) (Fin m) ℂ) (A : Matrix (Fin q) (Fin n) ℂ) :
    back J (test A) = test (A*J) := pull_pair J A A

theorem volume_one (n : ℕ) : volume n = test (1 : Mat n) := by
  have e : (1 : Mat n).row = Pi.basisFun ℂ (Fin n) := by
    ext i j
    rw [Matrix.row_apply,Matrix.one_apply,Pi.basisFun_apply,Pi.single_apply]
    simp only [eq_comm]
  rw [test,e,volume]

theorem back_volume (J : Mat n) :
    back J (volume n) = (normSq J.det : ℂ) • volume n := by
  conv_lhs => rw [volume_one]
  rw [back_test,Matrix.one_mul,test,pair_det,mul_conj]

theorem back_left {J K : Mat n} (h : K * J = 1) (v : Alg n) :
    back J (back K v) = v := by rw [back_mul,h,back_one]

theorem back_semipositive {J K : Mat n} (h : K * J = 1) {v : Alg n} (hv : SemipositiveAt q v) :
    SemipositiveAt q (back J v) := by
  intro A
  obtain ⟨c,hc,he⟩ := hv (A*K)
  refine ⟨c * normSq J.det,mul_nonneg hc (normSq_nonneg _),?_⟩
  have he' := congrArg (fun w ↦ back J w) he
  rw [map_mul,back_test,Matrix.mul_assoc,h,Matrix.mul_one,map_smul,back_volume,smul_smul] at he'
  rw [ofReal_mul]
  exact he'

theorem back_strong (J : Matrix (Fin n) (Fin m) ℂ) {v : Alg n} (hv : StrongAt p v) :
    StrongAt p (back J v) := by
  obtain ⟨l,c,f,hc,rfl⟩ := hv
  refine ⟨l,c,fun j ↦ (Matrix.of (f j) * J).row,hc,?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul]
    exact congrArg ((c i : ℂ) • ·) (pull_pair J (Matrix.of (f i)) (Matrix.of (f i)))

theorem back_invariants {J K : Mat n} (h : K * J = 1) (v : Alg n) (p q : ℕ) :
    (barAlg n (back J v) = back J v ↔ barAlg n v = v) ∧
    (SemipositiveAt q (back J v) ↔ SemipositiveAt q v) ∧
    (StrongAt p (back J v) ↔ StrongAt p v) := by
  have h' := mul_eq_one_comm.mp h
  have hi : Function.Injective (back J) := Function.LeftInverse.injective (back_left h')
  rw [← back_bar,hi.eq_iff]
  refine ⟨Iff.rfl,⟨fun hb ↦ ?_,back_semipositive h⟩,⟨fun hb ↦ ?_,back_strong J⟩⟩
  · simpa only [back_left h'] using back_semipositive h' hb
  · simpa only [back_left h'] using back_strong K hb

theorem pointwise_invariants {F G : H n → H n} {U V : Set (H n)} {x : H n}
    (h : Biholomorphic F G U V) (hx : x ∈ U) (v : Alg n) (p q : ℕ) :
    let w := back (Jacobian.hol F x) v
    (barAlg n w = w ↔ barAlg n v = v) ∧ (SemipositiveAt q w ↔ SemipositiveAt q v) ∧
    (StrongAt p w ↔ StrongAt p v) := back_invariants (h.jacobian_product hx) v p q

end ANNS.ChapterIII.Bidegree
