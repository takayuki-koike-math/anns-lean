module

public import ANNS.ChapterIII.RealJetTrace

/-! # ANNS III.2.82. Two real differentiations under convolution with a compactly supported smooth kernel. -/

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

open ContinuousLinearMap

theorem grad_convolve (hf : LocallyIntegrable f volume) (hk : HasCompactSupport g)
    (hg : ContDiff ℝ ∞ g) (v : H n) :
    grad v (f ⋆[lsmul ℝ ℝ] g) = (f ⋆[lsmul ℝ ℝ] grad v g) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  funext x
  have hi := (hk.fderiv ℝ).convolutionExists_right (L.precompR (H n)) hf
    (hg.continuous_fderiv (by simp)) x
  change fderiv ℝ (f ⋆[L] g) x v = _
  rw [(hk.hasFDerivAt_convolution_right L hf (hg.of_le (by simp)) x).fderiv,
    convolution_def,ContinuousLinearMap.integral_apply hi]
  rfl

theorem smooth_as_right (s : ℝ) (f : H n → ℝ) : smooth s f = (f ⋆[lsmul ℝ ℝ] rho s) := by
  funext x
  simp only [smooth_integral,convolution_def,lsmul_apply,smul_eq_mul,mul_comm]

theorem trace_convolve (hf : LocallyIntegrable f volume) (hs : 0 < s) (v x : H n) :
    traceDir v (smooth s f) x = ∫ y, f y * traceDir v (rho s) (x-y) := by
  have hg := rho_smooth (n := n) s
  have hk := rho_compact (n := n) hs
  have hd (w : H n) : grad w (grad w (smooth s f)) x =
      ∫ y, f y * grad w (grad w (rho s)) (x-y) := by
    rw [smooth_as_right,grad_convolve hf hk hg,grad_convolve hf (grad_compact w hk) (grad_smooth w hg)]
    rfl
  have hi (w : H n) : Integrable (fun y ↦ f y * grad w (grad w (rho s)) (x-y)) volume :=
    (grad_compact w (grad_compact w hk)).convolutionExists_right (lsmul ℝ ℝ) hf
      (grad_smooth w (grad_smooth w hg)).continuous x
  simp only [trace_grad v (smooth_contDiff hs hf),hd,trace_grad v hg,← mul_div_assoc,mul_add]
  rw [integral_div,integral_add (hi _) (hi _)]

end ANNS.ChapterIII.Plurisubharmonic.Representation
