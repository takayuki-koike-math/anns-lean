module

public import ANNS.ChapterIII.DistributionCriterion
public import ANNS.ChapterIII.ShrinkingKernels
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # ANNS III.2.82. Support and formal self-adjointness of the two-direction trace. -/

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
open Mollifier
open scoped Convolution
variable {n : ℕ} {s t r : ℝ} {g : H n → ℝ} {u : H n → WithBot ℝ} {V U : Set (H n)}

variable {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

def grad (v : H n) (f : H n → ℝ) (x : H n) := fderiv ℝ f x v

theorem grad_support (v : H n) (f : H n → ℝ) : tsupport (grad v f) ⊆ tsupport f :=
  (tsupport_comp_subset (g := fun l : H n →L[ℝ] ℝ ↦ l v) rfl _).trans (tsupport_fderiv_subset ℝ)

theorem grad_compact (v : H n) (h : HasCompactSupport f) : HasCompactSupport (grad v f) :=
  (h.fderiv ℝ).comp_left (g := fun l : H n →L[ℝ] ℝ ↦ l v) rfl

theorem grad_smooth (v : H n) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (grad v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem grad_twice (v : H n) (hf : ContDiff ℝ ∞ f) (x : H n) :
    grad v (grad v f) x = sndD f x v v := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold grad sndD
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem trace_grad (v : H n) (hf : ContDiff ℝ ∞ f) (x : H n) :
    traceDir v f x = (grad v (grad v f) x + grad (I • v) (grad (I • v) f) x)/4 := by
  rw [grad_twice _ hf,grad_twice _ hf,traceDir]

theorem trace_smooth (v : H n) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (traceDir v f) := by
  rw [funext (trace_grad v hf)]
  exact ((grad_smooth _ (grad_smooth _ hf)).add
    (grad_smooth _ (grad_smooth _ hf))).div_const _

theorem trace_zero (v : H n) (hf : ContDiff ℝ ∞ f) (hx : x ∉ tsupport f) :
    traceDir v f x = 0 := by
  have he (w : H n) : grad w (grad w f) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (grad_support _ _ (grad_support _ _ h)))
  rw [trace_grad v hf,he,he,zero_add,zero_div]

theorem trace_support (v : H n) (hf : ContDiff ℝ ∞ f) : tsupport (traceDir v f) ⊆ tsupport f :=
  closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (trace_zero v hf h)) (isClosed_tsupport _)

theorem product_finite (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    Integrable (fun x ↦ f x * g x) volume :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hk.mul_left

theorem ibp (v : H n) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (∫ x, f x * grad v g x) = - ∫ x, grad v f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (product_finite (grad_smooth v hf) hg hk)
    (product_finite hf (grad_smooth v hg) (grad_compact v hk))
    (product_finite hf hg hk) (fun x _ ↦ hf.differentiable (by simp) x)
    (fun x _ ↦ hg.differentiable (by simp) x)

theorem ibp_twice (v : H n) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (∫ x, f x * grad v (grad v g) x) = ∫ x, grad v (grad v f) x * g x := by
  rw [ibp v hf (grad_smooth _ hg) (grad_compact _ hk),ibp v (grad_smooth _ hf) hg hk,neg_neg]

end ANNS.ChapterIII.Plurisubharmonic.Representation
