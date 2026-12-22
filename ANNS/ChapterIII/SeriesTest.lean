module

public import ANNS.ChapterIII.SeriesVolume

/-! # ANNS III.2.100. Absolute convergence for test forms and their coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}


namespace Series

variable (P : Series p n)


theorem coefficients (hg : P.L1 g) (w : Alg n) :
    Summable fun i => ∫ z in (P.sheet i).box, ‖(P.sheet i).coeff g w z‖ := by
  obtain ⟨M,_,hM⟩ := sample_bound p w
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
    (fun i => ?_) (hg.summable.mul_left M)
  let Q := P.sheet i
  change (∫ z in Q.box, ‖Q.coeff g w z‖) ≤ M * Q.volumeTerm g
  rw [Piece.volumeTerm,← integral_const_mul]
  refine integral_mono_ae (Q.integrable_coeff (hg.piece i) w).norm
    ((Q.volumeTerm_integrable (hg.piece i)).const_mul _) ?_
  filter_upwards with z
  simp only [Piece.coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (hM _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

def majorant (g : H n → ℝ) (η : Field (Test Ω) n) (i : P.ι) :=
  ∫ z in (P.sheet i).box, ‖(P.sheet i).atPoint g η z‖

theorem absolute (hg : P.L1 g) (η : Field (Test Ω) n) : Summable (P.majorant g η) := by
  induction η using TensorProduct.inductionOn with
  | tmul φ w =>
    let C := ‖TestFunction.toBoundedContinuousFunctionCLM ℂ φ‖
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun i => ?_) ((P.coefficients hg w).mul_right C)
    let Q := P.sheet i
    change (∫ z in Q.box, ‖Q.atPoint g (φ ⊗ₜ[ℂ] w) z‖) ≤ (∫ z in Q.box, ‖Q.coeff g w z‖) * C
    rw [← integral_mul_const]
    refine integral_mono_ae (Q.integrable_test (hg.piece i) _).norm
      ((Q.integrable_coeff (hg.piece i) _).norm.mul_const _) ?_
    filter_upwards with z
    rw [Piece.atPoint_simple,norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((TestFunction.toBoundedContinuousFunctionCLM ℂ φ).norm_coe_le_norm _) (norm_nonneg _)
  | add η θ he ht =>
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun i => ?_) (he.add ht)
    let Q := P.sheet i
    have hη := (Q.integrable_test (hg.piece i) η).norm
    have hθ := (Q.integrable_test (hg.piece i) θ).norm
    change P.majorant g (η+θ) i ≤ P.majorant g η i + P.majorant g θ i
    rw [majorant,majorant,majorant,← integral_add hη hθ]
    apply integral_mono_ae (Q.integrable_test (hg.piece i) _).norm (hη.add hθ)
    filter_upwards with z
    rw [Piece.atPoint_add]
    exact norm_add_le _ _

theorem summable (hg : P.L1 g) (η : Field (Test Ω) n) :
    Summable fun i => (P.sheet i).integral (hg.piece i) η :=
  Summable.of_norm_bounded (P.absolute hg η) (fun _ => norm_integral_le_integral_norm _)

end Series

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
