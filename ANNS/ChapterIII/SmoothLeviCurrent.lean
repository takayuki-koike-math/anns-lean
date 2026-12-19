module

public import ANNS.ChapterIII.SmoothOnWindow
public import ANNS.ChapterIII.IrregularMatrix

/-! # ANNS III.2.112. The distributional Hessian of a smooth local function equals its regular Levi matrix -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}

open Jacobian Transport

theorem smooth_entries (hf : ContDiffOn ℝ ∞ f Ω) :
    entries (regular MeasureTheory.volume Ω (lift f)) =
      regularMatrix MeasureTheory.volume Ω (Levi.hessian (lift f)) := by
  have hi : L1 Ω f := hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hj (i j : Fin n) : LocallyIntegrableOn
      (fun x ↦ Levi.hessian (lift f) x i j) Ω MeasureTheory.volume := by
    apply ContinuousOn.locallyIntegrableOn _ Ω.isOpen.measurableSet
    intro x hx
    have hc : Continuous (fun M : OneOne.Mat n ↦ M i j) := by fun_prop
    exact (hc.continuousAt.comp (Levi.hessian_continuous (smooth_lift
      ((hf.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by simp))))).continuousWithinAt
  apply equal_matrix
  intro v ψ _
  obtain ⟨g,hg,he⟩ := smooth_window hf ψ.hasCompactSupport ψ.tsupport_subset
  have hh : ∫ x,f x * traceDir v ψ x = ∫ x,g x * traceDir v ψ x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport ψ
    · rw [(he x hx).eq_of_nhds]
    · have hn : x ∉ tsupport (traceDir v ψ) := fun hy ↦ hx (trace_support v ψ.contDiff hy)
      rw [image_eq_zero_of_notMem_tsupport hn,mul_zero,mul_zero]
  have hd := (regular_density (D := Levi.hessian (lift f)) hj).line v
  rw [trace_evaluation hi,hh,trace_ibp v hg ψ.contDiff ψ.hasCompactSupport,
    ← integral_complex_ofReal,hd.2 (complexify Ω ψ)]
  apply integral_congr_ae
  filter_upwards with x
  change ((traceDir v g x * ψ x : ℝ) : ℂ) = value (Levi.hessian (lift f) x) v * (ψ x : ℂ)
  rw [Complex.ofReal_mul,value_eq_h,trace_eq (hg.contDiffAt.of_le (by simp))]
  by_cases hx : x ∈ tsupport ψ
  · rw [same_hessian (he x hx)]
  · rw [image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,mul_zero,mul_zero]

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
