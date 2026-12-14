module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth primitives with a variable upper endpoint and parameters

The primitive is the actual Bochner integral from zero. Its joint smoothness
follows by rescaling to the fixed interval [0,1], including at upper endpoint
zero and for negative upper endpoints.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff Topology

namespace ANNS.ParameterPrimitive

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def primitive (β : ℝ × E → F) (z : ℝ × E) : F := ∫ t in (0 : ℝ)..z.1,β (t,z.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem primitive_rescale (β : ℝ × E → F) (z : ℝ × E) :
    primitive β z=z.1 • ∫ s in (0 : ℝ)..1,β (s*z.1,z.2) := by
  simpa only [zero_mul,one_mul,primitive] using
    (intervalIntegral.smul_integral_comp_mul_right (fun s ↦ β (s,z.2)) (a := 0) (b := 1) z.1).symm

theorem primitive_smooth {β : ℝ × E → F} (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (primitive β) := by
  have hr : ContDiff ℝ ∞ (fun z : (ℝ × E) × ℝ ↦ β (z.2*z.1.1,z.1.2)) :=
    hβ.comp ((contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd)
  have hi : ContDiff ℝ ∞ (fun z : ℝ × E ↦ ∫ s in (0 : ℝ)..1,β (s*z.1,z.2)) :=
    hr.parametric_intervalIntegral
  have he : primitive β=(fun z : ℝ × E ↦ z.1 • ∫ s in (0 : ℝ)..1,β (s*z.1,z.2)) :=
    funext (primitive_rescale β)
  rw [he]
  exact contDiff_fst.smul hi

variable [CompleteSpace F]

omit [NormedSpace ℝ E] in
theorem primitive_time_deriv {β : ℝ × E → F} (hβ : Continuous β) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ primitive β (s,x)) (β (t,x)) t := by
  have hc : Continuous (fun s : ℝ ↦ β (s,x)) := hβ.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end ANNS.ParameterPrimitive
