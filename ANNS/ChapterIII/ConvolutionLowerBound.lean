module

public import ANNS.ChapterIII.WeakComparison

/-! # ANNS III.2.112. Convolution preserves a constant lower bound for the complex Hessian -/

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

/-- Directional form of a lower bound on the (1,1) current.
The choice B(v) = Re(vᵀ M v̄) covers each constant Hermitian form M. -/
def DominatesTrace (Ω : Opens (H n)) (f : H n → ℝ) (B : H n → ℝ) : Prop :=
  ∀ v : H n,∀ ψ : RTest Ω,(∀ x,0 ≤ ψ x) →
    B v * (∫ x,ψ x) ≤ ∫ x,f x * traceDir v ψ x

variable {B : H n → ℝ}

theorem zero_bound : DominatesTrace Ω f 0 ↔ nonnegativeTrace Ω f := by
  simp [DominatesTrace,nonnegativeTrace]

theorem DominatesTrace.nonnegative (hb : DominatesTrace Ω f B) (hp : ∀ v,0 ≤ B v) :
    nonnegativeTrace Ω f := fun v ψ hn ↦
  (mul_nonneg (hp v) (integral_nonneg hn)).trans (hb v ψ hn)

theorem DominatesTrace.smooth (hb : DominatesTrace Ω f B)
    (hf : LocallyIntegrable g volume) (hs : 0 < s)
    (h : closedBall x s ⊆ Ω) (he : EqOn g f (closedBall x s)) (v : H n) :
    B v ≤ traceDir v (Mollifier.smooth s g) x := by
  have he' := hb v (kernelTest x hs h) (fun y ↦ rho_nonneg hs (x-y))
  change B v * (∫ y, rho s (x-y)) ≤ ∫ y, f y * traceDir v (reflectAt x (rho s)) y at he'
  rw [translated_one x hs,mul_one] at he'
  rw [trace_convolve hf hs]
  refine he'.trans_eq (integral_congr_ae (Eventually.of_forall ?_))
  intro y
  by_cases hy : y ∈ closedBall x s
  · simp only [he hy,trace_reflect (rho_smooth s)]
  have hz := trace_zero v (reflect_smooth (rho_smooth s) x)
    (show y ∉ tsupport (reflectAt x (rho s)) from fun h' ↦ hy (reflect_support x hs h'))
  rw [trace_reflect (rho_smooth s)] at hz
  simp only [trace_reflect (rho_smooth s),hz,mul_zero]

end ANNS.ChapterIII.Plurisubharmonic.Representation
