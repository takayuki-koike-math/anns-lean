module

public import ANNS.ChapterIII.SamuelThresholdMinor

/-! # ANNS III.2.71–72. Two determinant identities and the change of row degrees -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}
variable [Fintype σ] [DecidableEq σ]

theorem grade_update (p : σ → Multiset ι) (j : σ) (s : Multiset ι) :
    grade p + s.card = grade (Function.update p j s) + (p j).card := by
  unfold grade
  have h : (fun i => (Function.update p j s i).card) =
      Function.update (fun i => (p i).card) j s.card := by
    funext i
    by_cases t : i = j
    · simp [t]
    simp [t]
  rw [h,Finset.sum_update_of_mem (Finset.mem_univ _)]
  have e := Finset.sum_update_of_mem (Finset.mem_univ j) (fun i => (p i).card) (p j).card
  rw [Function.update_eq_self] at e
  rw [e]
  omega

theorem replace_det (M : Matrix σ σ A) (h : IsUnit M.det) (j : σ) (r : σ → A) :
    (M.updateRow j r).det = Matrix.vecMul r M⁻¹ j * M.det := by
  have e := M.det_updateRow_sum j (Matrix.vecMul r M⁻¹)
  rw [← Matrix.vecMul_eq_sum,Matrix.vecMul_vecMul,M.nonsing_inv_mul h,Matrix.vecMul_one] at e
  exact e

theorem bordered_det (M : Matrix σ σ A) (h : IsUnit M.det)
    (r c : σ → A) (a : A) :
    (Matrix.fromBlocks M (Matrix.of fun i (_ : Unit) => c i)
      (Matrix.of fun (_ : Unit) j => r j) (Matrix.of fun _ _ => a)).det =
        (a - ∑ j, Matrix.vecMul r M⁻¹ j * c j) * M.det := by
  let _ := M.invertibleOfIsUnitDet h
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,Matrix.det_unique (n := Unit),mul_comm]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
