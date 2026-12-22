module

public import ANNS.ChapterIII.VariableTraceOrder
public import ANNS.ChapterIII.PshWeakLimit

/-! # ANNS III.2.134. Passing a current lower bound to a decreasing sequence of weights -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open Plurisubharmonic.PotentialCurrent
open Function

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}


theorem TraceLower.of_decreasing {F : ℕ → H n → ℝ} {B : H n → H n → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hi : ∀ j,LocallyIntegrableOn (F j) Ω volume)
    (hm : ∀ x ∈ Ω,Antitone (fun j ↦ F j x))
    (hl : ∀ᵐ x ∂volume.restrict (Ω : Set _), Tendsto (fun j ↦ F j x) atTop (𝓝 (f x)))
    (hb : ∀ j,TraceLower Ω (F j) B) : TraceLower Ω f B := by
  intro v ψ hn
  have hφ := (ae_restrict_iff' Ω.isOpen.measurableSet).mp hl
  have hs := (trace_support v ψ.contDiff).trans ψ.tsupport_subset
  have hT : Tendsto (fun j ↦ ∫ x,F j x * traceDir v ψ x) atTop (𝓝 (∫ x,f x * traceDir v ψ x)) := by
    apply tendsto_integral_of_dominated_convergence _
      (fun j ↦ (trace_integrable (hi j) v ψ).aestronglyMeasurable)
      ((trace_integrable hf v ψ).norm.add (trace_integrable (hi 0) v ψ).norm)
    · intro j
      filter_upwards [hφ] with y hy
      by_cases ht : y ∈ tsupport (traceDir v ψ)
      · have h₁ := (hm y (hs ht)).le_of_tendsto (hy (hs ht)) j
        have h₂ := hm y (hs ht) (Nat.zero_le j)
        change ‖F j y * traceDir v ψ y‖ ≤ ‖f y * traceDir v ψ y‖ + ‖F 0 y * traceDir v ψ y‖
        simp only [norm_mul,← add_mul]
        exact mul_le_mul_of_nonneg_right (ANNS.OneVariable.abs_bound h₁ h₂) (norm_nonneg _)
      simp [image_eq_zero_of_notMem_tsupport ht]
    · filter_upwards [hφ] with y hy
      by_cases ht : y ∈ tsupport (traceDir v ψ)
      · exact (hy (hs ht)).mul_const _
      simp [image_eq_zero_of_notMem_tsupport ht]
  exact ge_of_tendsto hT (Eventually.of_forall fun j ↦ hb j v ψ hn)

end ANNS.ChapterIII.Plurisubharmonic.Representation
