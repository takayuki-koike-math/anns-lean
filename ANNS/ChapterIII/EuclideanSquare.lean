module

public import ANNS.ChapterIII.LineCurvature
public import ANNS.ChapterIII.PositiveFundamental
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # ANNS III.2.23. Euclidean square length in standard affine coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.FubiniStudy

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ComplexOrder Matrix

/-- This is the Euclidean square length, independently of the sup norm
used for smoothness of functions on H n. -/
def sq (z : H n) : ℝ := ∑ i, ‖z i‖ ^ 2

theorem sq_nonneg (z : H n) : 0 ≤ sq z := Finset.sum_nonneg fun _ _ ↦ _root_.sq_nonneg _

theorem sq_pos {z : H n} (h : z ≠ 0) : 0 < sq z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ ↦ _root_.sq_nonneg _) ⟨i,Finset.mem_univ _,
    pow_pos (norm_pos_iff.mpr hi) _⟩

theorem sq_coe (z : H n) : (sq z : ℂ) = ∑ i, z i * conj (z i) := by
  simp only [sq,Complex.ofReal_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem sq_one (z : H 1) : sq z = ‖z 0‖^2 := Fin.sum_univ_one _

theorem coord_deriv (i : Fin n) (z : H n) :
    HasFDerivAt (fun v : H n ↦ v i) (ContinuousLinearMap.proj (R := ℂ) i) z :=
  (ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).hasFDerivAt

theorem smooth_sq : ContDiff ℝ ∞ (sq (n := n)) := by
  apply ContDiff.sum
  intro i _
  have h : ContDiff ℝ ∞ (fun z : H n ↦ z i) := contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) i
  exact h.norm_sq ℂ

end ANNS.ChapterIII.FubiniStudy
