module

public import ANNS.ChapterI.CarlemanSquares

/-! # Homogeneity and joint continuity of the quadratic terms
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}

def size (z : X n) : ℝ := ∑ i,(z i)^2

def Positive (a : Mat n) (x : X n) := ∀ z : X n,z ≠ 0 → 0 < q a x z

theorem size_nonneg (z : X n) : 0 ≤ size z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem size_pos {z : X n} (hz : z ≠ 0) : 0 < size z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (f := fun j ↦ z j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

theorem size_smul (c : ℝ) (z : X n) : size (c • z) = c^2 * size z := by
  simp [size,mul_pow,Finset.mul_sum]

theorem act_smul (a : Mat n) (x z : X n) (c : ℝ) (i : Fin n) :
    act a x (c • z) i = c * act a x z i := by
  unfold act
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

theorem gradForm_smul (a : Mat n) (Y : Vec n) (H : ℝ) (x z : X n) (c : ℝ) :
    gradForm a Y H x (c • z) = c^2 * gradForm a Y H x z := by
  have hq : q a x (c • z) = c^2 * q a x z := by
    unfold q
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [act_smul,Pi.smul_apply,smul_eq_mul]; ring
  have hs : shear a Y x (c • z) = c^2 * shear a Y x z := by
    unfold shear
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [act_smul,Finset.mul_sum,Finset.mul_sum (a := act a x z i),Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.smul_apply,smul_eq_mul]; ring
  have hd : drift a Y x (c • z) = c^2 * drift a Y x z := by
    simp only [drift,variation,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  unfold gradForm
  rw [hq,hs,hd]
  ring

end ANNS.Carleman
