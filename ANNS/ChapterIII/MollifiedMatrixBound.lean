module

public import ANNS.ChapterIII.SingularSmallerBall

/-! # ANNS III.2.112. Pointwise Hermitian lower bound on the mollified weight -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

open Positivity OneOne Levi Hypersurface Jet MeasureCoefficients TensorProduct Complex
open scoped TensorProduct

variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

open Mollifier
open scoped Convolution
variable {s t r : ℝ} {g : H n → ℝ} {u : H n → WithBot ℝ} {V U : Set (H n)}

theorem Regularizes.matrix_bound {M : Mat n} {F : ℕ → H n → ℝ}
    (h : Regularizes V f u (fun v ↦ (OneOne.h M v v).re) F)
    (hm : M.PosSemidef) (j : ℕ) (hx : x ∈ V) :
    (hessian (lift (F j)) x - M).PosSemidef := by
  have hf := (h.smooth j).contDiffAt (x := x) |>.of_le (m := 2) (by simp)
  apply (lines_iff_posSemidef ((hermitian hf).sub hm.isHermitian)).mp
  intro v
  have he : OneOne.h (hessian (lift (F j)) x - M) v v =
      OneOne.h (hessian (lift (F j)) x) v v - OneOne.h M v v := by
    simp only [h_matrix,Matrix.sub_mulVec,dotProduct_sub]
  rw [he,sub_nonneg,← trace_eq hf]
  exact Complex.le_def.mpr ⟨h.bound j x hx v,(Complex.le_def.mp (h_semidef hm v)).2.symm⟩

end ANNS.ChapterIII.Plurisubharmonic.Representation
