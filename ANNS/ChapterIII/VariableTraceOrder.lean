module

public import ANNS.ChapterIII.ContinuousTestOrder
public import ANNS.ChapterIII.ConvolutionLowerBound

/-! # ANNS III.2.113. Continuous lower bounds in the directional distributional Hessian criterion -/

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


def TraceLower (Ω : Opens (H n)) (f : H n → ℝ) (B : H n → H n → ℝ) : Prop :=
  ∀ v,∀ ψ : RTest Ω,(∀ x,0 ≤ ψ x) →
    (∫ x,B v x * ψ x) ≤ ∫ x,f x * traceDir v ψ x

theorem trace_on_window (hf : ContDiffOn ℝ ∞ f Ω) (v : H n) (ψ : RTest Ω) :
    (∫ x,f x * traceDir v ψ x) = ∫ x,(h (Levi.hessian (lift f) x) v v).re * ψ x := by
  obtain ⟨g,hg,he⟩ := smooth_window hf ψ.hasCompactSupport ψ.tsupport_subset
  have hh : ∫ x,f x * traceDir v ψ x = ∫ x,g x * traceDir v ψ x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport ψ
    · rw [(he x hx).eq_of_nhds]
    · have hn : x ∉ tsupport (traceDir v ψ) := fun hy ↦ hx (trace_support v ψ.contDiff hy)
      rw [image_eq_zero_of_notMem_tsupport hn,mul_zero,mul_zero]
  rw [hh,trace_ibp v hg ψ.contDiff ψ.hasCompactSupport]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport ψ
  · rw [← same_hessian (he x hx),← trace_eq (hg.contDiffAt.of_le (by simp)),Complex.ofReal_re]
  rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]

theorem smooth_trace_lower_iff (hf : ContDiffOn ℝ ∞ f Ω)
    {B : H n → H n → ℝ} (hc : ∀ v,ContinuousOn (B v) Ω) :
    TraceLower Ω f B ↔ ∀ v,∀ x ∈ Ω,B v x ≤ (h (Levi.hessian (lift f) x) v v).re := by
  have hd (v : H n) : ContinuousOn (fun x ↦ (h (Levi.hessian (lift f) x) v v).re) Ω := by
    intro x hx
    have he : Continuous (fun M : OneOne.Mat n ↦ (h M v v).re) := by
      simp only [h_matrix, dotProduct, Matrix.mulVec]
      fun_prop
    exact (he.continuousAt.comp (Levi.hessian_continuous (smooth_lift
      ((hf.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by simp))))).continuousWithinAt
  simp only [TraceLower,trace_on_window hf]
  exact forall_congr' fun v ↦ test_order (hc v) (hd v)

theorem TraceLower.nonnegative {B : H n → H n → ℝ} (hb : TraceLower Ω f B)
    (hp : ∀ v,∀ x ∈ Ω,0 ≤ B v x) : nonnegativeTrace Ω f := by
  intro v ψ hn
  refine le_trans (integral_nonneg fun x ↦ ?_) (hb v ψ hn)
  by_cases hx : x ∈ Ω
  · exact mul_nonneg (hp v x hx) (hn x)
  simp [ψ.zero_on_compl hx]

end ANNS.ChapterIII.Plurisubharmonic.Representation
