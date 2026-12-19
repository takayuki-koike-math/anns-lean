module

public import ANNS.ChapterIII.NormalEntry
public import ANNS.ChapterIII.IntersectionPoint

/-! # ANNS III.2.101. The complementary minor and the tangent test carry the same norm square -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

open OneOne Plurisubharmonic.Representation

theorem determinant_embed (j : Fin 2) (A : Matrix (Fin 1) (Fin 2) ℂ) :
    (A * LinearMap.toMatrix' (embed j).toLinearMap).det = A 0 j := by
  rw [Matrix.det_fin_one,Matrix.mul_apply]
  have he (a : Fin 2) : LinearMap.toMatrix' (embed j).toLinearMap a 0 = e j a := by
    rw [← tangent_e]
    rfl
  simp [he,e,Pi.single_apply]

theorem axis_sample (j : Fin 2) (A : Matrix (Fin 1) (Fin 2) ℂ) :
    sample (embed j) (test A) = 2 * (Complex.normSq (A 0 j) : ℂ) := by
  rw [sample_apply,test,pair_value,determinant_embed,pow_one]

abbrev split : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv

theorem determinant_rows (he : i ≠ j) (A : Matrix (Fin 1) (Fin 2) ℂ) :
    (rows split (singleRow i) A).det * conj (rows split (singleRow i) A).det =
      (Complex.normSq (A 0 j) : ℂ) := by
  have h0 : (rows split (singleRow i) A) 0 = singleRow i 0 := rfl
  have h1 : (rows split (singleRow i) A) 1 = A 0 := rfl
  rw [Matrix.det_fin_two,h0,h1,← Complex.mul_conj]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp [singleRow,Matrix.one_apply]

theorem constant_test (A : Matrix (Fin 1) (Fin 2) ℂ) (φ : Test plane) :
    rowTest (A := fun _ ↦ A) (fun _ _ ↦ contDiffOn_const) φ = φ ⊗ₜ[ℂ] test A := by
  apply includeForm_injective
  apply evaluate_ext
  intro z hz
  rw [rowTest_apply _ _ hz,include_ev,ev_simple]

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
