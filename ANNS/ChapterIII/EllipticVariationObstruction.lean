module

public import ANNS.ChapterIII.EllipticVariationLattice

/-! # ANNS Exercise III.1. A nonzero horizontal velocity is incompatible with the two periods -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function Metric TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.EllipticVariation

open ComplexGeometry ComplexTangent ANNS
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

variable {f : ℂ → ℂ} {c : ℂ}

/-- Vertical coefficients after lifting the central fiber to the plane. -/
def PeriodRule (c : ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ,∀ k : Pair,π k = 0 → f (z + value Complex.I k) = f z + (k 1 : ℂ) * c

theorem PeriodRule.derivative (r : PeriodRule c f) (d : Differentiable ℂ f)
    (z : ℂ) (k : Pair) (hk : π k = 0) :
    deriv f (z + value Complex.I k) = deriv f z := by
  let u := value Complex.I k
  have h : HasDerivAt (fun w => f (w+u)) (deriv f (z+u)) z := by
    simpa only [mul_one,comp_def] using! (d (z+u)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const u)
  rw [show (fun w => f (w+u)) = fun w => f w + (k 1 : ℂ) * c from
    funext (fun w => r w k hk)] at h
  exact h.unique ((d z).hasDerivAt.add_const _)

theorem PeriodRule.zero (r : PeriodRule c f) (d : Differentiable ℂ f) : c = 0 := by
  have dd := d.deriv
  have h := periodic_bounded dd.continuous (r.derivative d)
  have hd (z : ℂ) : HasDerivAt (fun w => f w - deriv f 0 * w) 0 z := by
    have g := (d z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul (deriv f 0))
    rwa [mul_one,dd.apply_eq_apply_of_bounded h z 0,sub_self] at g
  have he (z : ℂ) : f z - deriv f 0 * z = f 0 := by
    simpa using isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun w _ => (hd w).differentiableAt.differentiableWithinAt)
      (fun w _ => (hd w).deriv) (mem_univ z) (mem_univ 0)
  have h1 : f 1 = f 0 := by
    simpa [value] using r 0 _ (integer_period 1 0)
  have hi : f Complex.I = f 0 + c := by
    simpa [value] using r 0 _ (integer_period 0 1)
  have hz : deriv f 0 = 0 := by simpa [h1] using he 1
  simpa [hi,hz] using he Complex.I

end ANNS.ChapterIII.EllipticVariation
