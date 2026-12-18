module

public import ANNS.ChapterIII.ConvolutionJet

/-! # ANNS III.2.82. Reflection and translation of the kernel. Both derivative signs cancel in the trace. -/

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

def reflectAt (x : H n) (f : H n → ℝ) (y : H n) := f (x-y)

theorem grad_reflect (hf : ContDiff ℝ ∞ f) (v x : H n) :
    grad v (reflectAt x f) = -reflectAt x (grad v f) := by
  ext y
  have h := ((hf.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)).fderiv
  change fderiv ℝ (f ∘ HSub.hSub x) y v = -fderiv ℝ f (x-y) v
  rw [h]
  simp

theorem reflect_smooth (hf : ContDiff ℝ ∞ f) (x : H n) : ContDiff ℝ ∞ (reflectAt x f) :=
  hf.comp (contDiff_const.sub contDiff_id)

theorem twice_reflect (hf : ContDiff ℝ ∞ f) (v x y : H n) :
    grad v (grad v (reflectAt x f)) y = grad v (grad v f) (x-y) := by
  have he (g : H n → ℝ) : grad v (-g) y = -grad v g y := by
    simp only [grad,fderiv_neg,_root_.neg_apply]
  rw [grad_reflect hf,he,grad_reflect (grad_smooth _ hf),Pi.neg_apply,neg_neg]
  rfl

theorem trace_reflect (hf : ContDiff ℝ ∞ f) (v x y : H n) :
    traceDir v (reflectAt x f) y = traceDir v f (x-y) := by
  rw [trace_grad _ (reflect_smooth hf x),trace_grad _ hf,twice_reflect hf,twice_reflect hf]

theorem reflect_support (x : H n) (hs : 0 < s) :
    tsupport (reflectAt x (rho s)) ⊆ closedBall x s := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall,dist_eq_norm_sub']
  exact le_of_not_gt fun h ↦ hy (rho_zero hs h.le)

def kernelTest (x : H n) (hs : 0 < s) (h : closedBall x s ⊆ Ω) : RTest Ω :=
  ⟨reflectAt x (rho s),reflect_smooth (rho_smooth s) x,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (reflect_support x hs),
    (reflect_support x hs).trans h⟩

theorem weak_smooth_point (hf : LocallyIntegrable g volume) (hp : nonnegativeTrace Ω f)
    (hs : 0 < s) (h : closedBall x s ⊆ Ω) (heq : EqOn g f (closedBall x s)) (v : H n) : 0 ≤ traceDir v (smooth s g) x := by
  have he := hp v (kernelTest x hs h) (fun y ↦ rho_nonneg hs (x-y))
  rw [trace_convolve hf hs]
  change 0 ≤ ∫ y, f y * traceDir v (reflectAt x (rho s)) y at he
  refine he.trans_eq (integral_congr_ae (Eventually.of_forall ?_))
  intro y
  by_cases hy : y ∈ closedBall x s
  · simp only [heq hy,trace_reflect (rho_smooth s)]
  have hz := trace_zero v (reflect_smooth (rho_smooth s) x)
    (show y ∉ tsupport (reflectAt x (rho s)) from fun h' ↦ hy (reflect_support x hs h'))
  rw [trace_reflect (rho_smooth s)] at hz
  simp only [trace_reflect (rho_smooth s),hz,mul_zero]

end ANNS.ChapterIII.Plurisubharmonic.Representation
