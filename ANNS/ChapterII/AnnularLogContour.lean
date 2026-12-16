module

public import ANNS.ChapterII.AnnularLogFTC
public import ANNS.ChapterII.AnnulusBoundaryFunctions
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # ANNS Exercise II.2, Appendix p.885. Integral of the logarithmic derivative along the positively oriented unit circle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.AnnularExponential

open scoped Topology
open Set Filter MeasureTheory unitInterval ANNS.LineClass ANNS.AlgebraicTopology

theorem circle_parameter (t : I) :
    circleMap 0 1 (2 * Real.pi * t.val) = (traverse t).val := by
  rw [circleMap_zero,Complex.ofReal_one,one_mul,traverse_exp]
  congr 1
  unfold period
  push_cast
  ring

theorem circle_domain (x : ℝ) : circleMap 0 1 x ∈ domain := by
  change 1 / 2 < ‖circleMap 0 1 x‖ ∧ ‖circleMap 0 1 x‖ < 2
  rw [norm_circleMap_zero,abs_one]
  norm_num

/-- The argument integral in the final paragraph of I.9, specialized to the annulus. -/
theorem circle_winding (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f domain)
    (hn : ∀ z ∈ domain, f z ≠ 0) (g : C(domain,ℂˣ)) (he : ∀ z, f z.val = (g z).val) :
    (∮ z in C(0,1), deriv f z / f z) / period = (wind g : ℂ) := by
  let c := circleMap 0 1
  let H (x : ℝ) := deriv f (c x) * deriv c x
  have hd : ∀ x : ℝ, HasDerivAt (f ∘ c) (H x) x := fun x ↦
    ((hf _ (circle_domain x)).differentiableAt (open_domain.mem_nhds (circle_domain x))).hasDerivAt.comp x
      ((differentiable_circleMap 0 1 x).hasDerivAt)
  have hp : 0 < 2 * Real.pi := by positivity
  have hcd : Continuous (deriv c) := by
    simp only [c,funext (deriv_circleMap 0 1)]
    exact (continuous_circleMap _ _).mul continuous_const
  have hdf : Continuous (fun x ↦ deriv f (c x)) :=
    ((hf.contDiffOn (n := 1) open_domain).continuousOn_deriv_of_isOpen open_domain le_rfl).comp_continuous
      (continuous_circleMap _ _) circle_domain
  have hi : Continuous (fun x ↦ H x / (f ∘ c) x) :=
    (hdf.mul hcd).div (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt)
      (fun x ↦ hn _ (circle_domain x))
  have he' (t : I) : (f ∘ c) (2 * Real.pi * t.val) = (around g t).val := by
    rw [Function.comp_apply,show c _ = (traverse t).val from circle_parameter t]
    exact he (traverse t)
  refine Eq.trans ?_ (argument_integral _ (around_closed g) hp _ H he' (fun x _ ↦ hd x)
    (hi.intervalIntegrable _ _))
  apply congrArg (· / period)
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro x _
  change deriv c x * (deriv f (c x) / f (c x)) = deriv f (c x) * deriv c x / f (c x)
  rw [← mul_div_assoc,mul_comm]

end ANNS.ChapterII.AnnularExponential
