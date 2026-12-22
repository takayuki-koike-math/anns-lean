module

public import ANNS.ChapterIII.RealLevi

/-! # ANNS III.2.154. Contraction of a bilinear form in a real frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1620000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open Set Filter Function ANNS.EllipticLocal Jet
open scoped ContDiff Topology Manifold
variable {n m : ℕ}

def turn (n : ℕ) : R n ≃L[ℝ] R n where
  toLinearMap := (-J n).toLinearMap
  invFun := J n
  left_inv v := by
    change J n (-(J n v)) = v
    rw [map_neg,rotate_twice,neg_neg]
  right_inv v := by
    change -(J n (J n v)) = v
    rw [rotate_twice,neg_neg]
  continuous_toFun := (-J n).continuous
  continuous_invFun := (J n).continuous

theorem turn_apply (v : R n) : turn n v = -(J n v) := rfl

theorem turn_symm (v : R n) : (turn n).symm v = J n v := rfl

def contraction (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Chart m →L[ℝ] Chart m →L[ℝ] ℝ) :=
  ∑ i, ∑ j, A i j * B (Pi.basisFun ℝ (Fin m) i) (Pi.basisFun ℝ (Fin m) j)

theorem expansion (B : Chart m →L[ℝ] Chart m →L[ℝ] ℝ) (v : Chart m) :
    B v v = ∑ i, ∑ j, v i * v j * B (Pi.basisFun ℝ (Fin m) i)
      (Pi.basisFun ℝ (Fin m) j) := by
  let e := Pi.basisFun ℝ (Fin m)
  have h : (∑ i, v i • e i) = v := e.sum_repr v
  conv_lhs => rw [← h]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,e]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem contraction_eq {A : Matrix (Fin m) (Fin m) ℝ}
    (B : Chart m →L[ℝ] Chart m →L[ℝ] ℝ) (b : Fin m → Chart m)
    (e : ∀ i j, ∑ k, b k i * b k j = A i j) :
    (∑ k, B (b k) (b k)) = contraction A B := by
  simp only [expansion B,contraction,← e,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem pair_pos {A : Matrix (Fin (2*n)) (Fin (2*n)) ℝ}
    (B : R n →L[ℝ] R n →L[ℝ] ℝ) (b : Fin (2*n) → R n)
    (e : ∀ i j, ∑ k, b k i * b k j = A i j)
    (r : ∀ i j, ∑ k, J n (b k) i * J n (b k) j = A i j)
    (p : 0 < contraction A B) : ∃ v, 0 < B v v + B (J n v) (J n v) := by
  by_contra! h
  have t := Finset.sum_nonpos (s:=Finset.univ) fun k _ => h (b k)
  rw [Finset.sum_add_distrib,contraction_eq B b e,
    contraction_eq B (fun k => J n (b k)) r] at t
  exact (not_lt.mpr t) (add_pos p p)

end ANNS.ChapterIII.QConvexity.RealModel

