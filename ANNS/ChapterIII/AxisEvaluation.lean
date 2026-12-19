module

public import ANNS.ChapterIII.CrossingMass

/-! # ANNS III.2.101. Evaluation of a complex Hessian on the two real tangent vectors of a complex line -/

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

theorem sample_pair (L : H 1 →L[ℂ] H n) (A : Mat n) :
    sample L (ppForm singleRow A) = 2 * OneOne.h A (L (e 0)) (L (e 0)) := by
  have hl : (fun i ↦ L (paired 1 i)) = ![L (e 0),Complex.I • L (e 0)] := by
    funext i
    fin_cases i
    · exact congrArg L (paired_left (0 : Fin 1))
    exact (congrArg L (paired_right (0 : Fin 1))).trans (map_smul L _ _)
  rw [sample_apply,hl,realize_pp,realize11_ppForm (fun _ ↦ A) (0 : H n),NormalCoordinates.form_value]
  change Complex.I * (OneOne.h A _ _ - OneOne.h A _ _) = _
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [h_right,h_left,Complex.conj_I]
  linear_combination (-2 * OneOne.h A (L (e 0)) (L (e 0))) * Complex.I_sq

theorem sample_second (L : H 1 →L[ℂ] H n) (φ : Test Ω) {x : H n} (hx : x ∈ Ω) :
    Complex.I * sample L (Frame.ev x
      (onTests Ω .hol (onTests Ω .anti (φ ⊗ₜ[ℂ] 1)))) =
      2 * contractTest (L (e 0)) φ x := by
  rw [← include_ev,includeForm_derivative,includeForm_derivative,includeForm_pure,
    ← smul_eq_mul,← map_smul,← map_smul,iddbar_form _ hx,sample_pair,contractTest_apply]
  rfl

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
