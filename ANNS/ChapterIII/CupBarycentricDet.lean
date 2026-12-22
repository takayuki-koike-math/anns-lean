module

public import ANNS.ChapterIII.CupAffineStep

/-! # Determinant of a simplex in full barycentric coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
namespace GeometricIteration
open SubdivisionUniversal
open Matrix
open scoped Matrix
variable {p : ℕ}

def full (v : Tuple p) : Matrix (Fin (p+1)) (Fin (p+1)) ℝ :=
  Matrix.of fun i j => (v j).down.weights i

def delta (v : Tuple p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => full v i.succ j.succ - full v i.succ 0

def basisChange (p : ℕ) : Matrix (Fin (p+1)) (Fin (p+1)) ℝ :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then 1 else -1) else if i = j then 1 else 0

def normal (v : Tuple p) : Matrix (Fin (p+1)) (Fin (p+1)) ℝ :=
  Matrix.of fun i j => Fin.cases (if j = 0 then (1:ℝ) else 0)
    (fun a => Fin.cases (full v a.succ 0) (fun b => delta v a b) j) i

theorem basisChange_det (p : ℕ) : (basisChange p).det = 1 := by
  rw [Matrix.det_succ_column_zero,Finset.sum_eq_single 0]
  · have h : (basisChange p).submatrix Fin.succ Fin.succ = 1 := by
      ext i j
      simp [basisChange,Matrix.one_apply]
    simp [h,show basisChange p 0 0 = 1 by simp [basisChange]]
  · intro i _ hi
    simp [basisChange,hi]
  · simp

theorem normal_det (v : Tuple p) : (normal v).det = (delta v).det := by
  rw [Matrix.det_succ_row_zero,Finset.sum_eq_single 0]
  · have h : (normal v).submatrix Fin.succ Fin.succ = delta v := by
      ext i j
      simp [normal]
    simp [h,show normal v 0 0 = 1 by simp [normal]]
  · intro i _ hi
    simp [normal,hi]
  · simp

theorem full_sum (v : Tuple p) (i : Fin (p+1)) :
    full v 0 i + (∑ j : Fin p,full v j.succ i) = 1 := by
  rw [← Fin.sum_univ_succ (fun j => full v j i)]
  exact (v i).down.total_of_fintype

theorem full_det (v : Tuple p) : (full v).det = (delta v).det := by
  have h : full v * basisChange p = basisChange p * normal v := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        simp [basisChange,normal]
        linarith [full_sum v 0]
      | succ j =>
        simp [basisChange,normal,delta,Finset.sum_sub_distrib]
        linarith [full_sum v 0,full_sum v j.succ]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [basisChange,normal]
      | succ j => simp [basisChange,normal,delta]; ring
  have hh := congrArg Matrix.det h
  rwa [Matrix.det_mul,Matrix.det_mul,basisChange_det,one_mul,mul_one,normal_det] at hh

theorem param_linear (v : Tuple p) :
    param v = fun x => (fromStandard p (v 0).down).val + delta v *ᵥ x := by
  funext x i
  change (∑ j,barycentric p x j * full v i.succ j) =
    full v i.succ 0 + ∑ j,delta v i j * x j
  rw [Fin.sum_univ_succ]
  change (1-∑ j,x j) * full v i.succ 0 + (∑ j,x j * full v i.succ j.succ) = _
  simp only [delta,of_apply,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp_rw [mul_comm (x _)]
  ring

theorem param_det (v : Tuple p) (x : ModelSpace p) :
    (fderiv ℝ (param v) x).det = (full v).det := by
  have h : HasFDerivAt (param v) (delta v).toLin'.toContinuousLinearMap x := by
    rw [param_linear]
    exact (delta v).toLin'.toContinuousLinearMap.hasFDerivAt.const_add _
  rw [full_det,h.fderiv,ContinuousLinearMap.det,← LinearMap.det_toMatrix']
  exact congrArg Matrix.det (LinearMap.toMatrix'_toLin' _)

end GeometricIteration
end ANNS.ChapterIII.IntersectionCup
