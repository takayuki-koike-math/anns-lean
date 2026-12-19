module

public import ANNS.ChapterIII.InducedMass

/-! # ANNS III.2.100. Absolute integrability of weighted coefficients by division by the Gram density -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

namespace Piece

variable (P : Piece p n)

def ratio (w : Alg n) (z : Model p) : ℂ :=
  sample (P.L z) w / (J (P.L z) : ℂ)

theorem ratio_bound (w : Alg n) : ∃ M : ℝ, ∀ z, ‖P.ratio w z‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := sample_bound p w
  refine ⟨M,fun z ↦ ?_⟩
  rw [ratio,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (J_nonneg _)]
  rcases (J_nonneg (P.L z)).eq_or_lt with he|hl
  · rw [← he,div_zero]; exact hM
  exact (div_le_iff₀ hl).mpr (h _)

theorem ratio_measurable (w : Alg n) :
    AEStronglyMeasurable (P.ratio w) (MeasureTheory.volume.restrict P.box) := by
  have h := (sample_continuous w).comp_continuousOn P.frame
  have h' := (Complex.continuous_ofReal.comp J_continuous).comp_continuousOn P.frame
  exact ((h.aestronglyMeasurable P.compact.measurableSet).aemeasurable.div
    (h'.aestronglyMeasurable P.compact.measurableSet).aemeasurable).aestronglyMeasurable

def coeff (g : H n → ℝ) (w : Alg n) (z : Model p) :=
  (P.w z : ℂ) * (g (P.F z) : ℂ) * sample (P.L z) w

theorem coeff_eq (g : H n → ℝ) (w : Alg n) (z : Model p) :
    P.coeff g w z = P.ratio w z * (P.mass g z : ℂ) * (P.w z : ℂ) := by
  rw [coeff,ratio,mass,Complex.ofReal_mul]
  by_cases h : J (P.L z) = 0
  · rw [h,sample_zero _ h]
    simp
  have h' : (J (P.L z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  field_simp

theorem integrable_coeff (hg : P.L1 g) (w : Alg n) :
    IntegrableOn (P.coeff g w) P.box MeasureTheory.volume := by
  obtain ⟨M,hM⟩ := P.ratio_bound w
  have hi : IntegrableOn (fun z ↦ (P.mass g z : ℂ)) P.box MeasureTheory.volume :=
    Integrable.ofReal hg
  have hi' := Integrable.bdd_mul hi (P.ratio_measurable w) (Eventually.of_forall hM)
  rw [show P.coeff g w = _ from funext (P.coeff_eq g w)]
  exact IntegrableOn.mul_continuousOn hi' (Complex.continuous_ofReal.comp_continuousOn P.weight)
    P.compact

end Piece

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
