module

public import ANNS.ChapterIII.CurvatureMatrix
public import ANNS.ChapterIII.PositiveFundamental

/-! # ANNS III.2.26. The quantitative lower bound in the solution of the mini-exercise -/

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

theorem lower_estimate (z v : H n) :
    sq v / radial 1 z ^ 2 ≤ (OneOne.h (curvature 1 z) v v).re := by
  rw [fs_h,Complex.ofReal_re]
  apply div_le_div_of_nonneg_right _ (_root_.sq_nonneg _)
  have h := pairing_bound (star z) v
  rw [sq_star] at h
  rw [radial,one_mul,add_mul,one_mul]
  linarith

theorem fs_pos (z : H n) (v : H n) (hv : v ≠ 0) :
    0 < (OneOne.h (curvature 1 z) v v).re :=
  lt_of_lt_of_le (div_pos (sq_pos hv) (pow_pos (radial_pos z) _)) (lower_estimate z v)

theorem fs_hermitian (z : H n) : (curvature 1 z).IsHermitian := by
  apply Levi.hessian_real
  · have hu := (potential_smooth (n := n) 1).contDiffAt
      ((region 1 n).isOpen.mem_nhds (show z ∈ region 1 n from radial_pos z))
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z (hu.of_le (by simp))
  exact Eventually.of_forall fun _ ↦ Complex.conj_ofReal _

theorem fs_posDef (z : H n) : (curvature 1 z).PosDef := by
  rw [← Matrix.transpose_transpose (curvature 1 z)]
  apply Matrix.PosDef.transpose
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨(fs_hermitian z).transpose,?_⟩
  intro v hv
  change 0 < OneOne.h (curvature 1 z) v v
  have h := fs_pos z v hv
  rw [fs_h,Complex.ofReal_re] at h
  rw [fs_h,Complex.zero_lt_real]
  exact h

theorem fs_positive (z : H n) :
    ComplexGeometry.Fundamental.Positive (ppForm singleRow (curvature 1 z)) :=
  (ComplexGeometry.Fundamental.positive_iff _).mpr (fs_posDef z)

end ANNS.ChapterIII.FubiniStudy
