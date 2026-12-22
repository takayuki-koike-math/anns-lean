module

public import ANNS.ChapterIII.PositiveTestRestriction

/-! # ANNS III.2.82. The positive-test criterion gives actual measures and the semipositivity definition of III.1.5–6. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory MeasureTheory.Measure Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

variable {n : ℕ} {Ω : Opens (H n)}

theorem positive_iff {L : Test Ω →ₗ[ℂ] ℂ} :
    IsPositiveMeasure Ω L ↔ Nonnegative L := by
  refine ⟨fun h ψ hψ ↦ h.nonneg _ (complexify_nonneg hψ),fun h ↦ ?_⟩
  obtain ⟨μ,hμ,he⟩ := represented (restriction L)
    (fun ψ hψ ↦ (Complex.nonneg_iff.mp (h ψ hψ)).1)
  refine ⟨_,local_map μ,fun φ ↦ ?_⟩
  have hi : Integrable (fun z : Ω ↦ φ z) μ :=
    (φ.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport (compact_restrict φ)
  rw [integral_map measurable_subtypeVal.aemeasurable φ.continuous.aestronglyMeasurable,
    h.split,he,he]
  change (((∫ z : Ω, (φ z).re ∂μ) : ℝ) : ℂ) + Complex.I * (∫ z : Ω, (φ z).im ∂μ) = _
  have hre : (∫ z : Ω, (φ z).re ∂μ) = (∫ z : Ω, φ z ∂μ).re := integral_re hi
  have him : (∫ z : Ω, (φ z).im ∂μ) = (∫ z : Ω, φ z ∂μ).im := integral_im hi
  rw [hre,him,mul_comm,Complex.re_add_im]

open MeasureCoefficients Positivity OneOne

def directionalTest (T : Matrix (Fin n) (Fin n) (Current Ω)) (v : H n) :
    Test Ω →ₗ[ℂ] ℂ where
  toFun φ := value (matrixOf T φ) v
  map_add' φ ψ := by simp [value,matrixOf,add_mul,Finset.sum_add_distrib]
  map_smul' c φ := by simp [value,matrixOf,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem directionalTest_apply (T : Matrix (Fin n) (Fin n) (Current Ω)) (v : H n) (φ : Test Ω) :
    directionalTest T v φ = value (matrixOf T φ) v := rfl

theorem positiveLines_iff {T : Matrix (Fin n) (Fin n) (Current Ω)} :
    PositiveLines T ↔ ∀ v,Nonnegative (directionalTest T v) :=
  forall_congr' (fun v ↦ positive_iff (L := directionalTest T v))

theorem semipositive_iff {T : Matrix (Fin n) (Fin n) (Current Ω)} (hn : 1 ≤ n) :
    SemipositiveCurrent (Positivity.split hn) singleRow T ↔
      ∀ (v : H n) (ψ : RTest Ω), (∀ x,0 ≤ ψ x) → 0 ≤ value (matrixOf T (complexify Ω ψ)) v :=
  (semipositive_iff_lines hn).trans positiveLines_iff

end ANNS.ChapterIII.Plurisubharmonic.Representation
