module

public import ANNSUedaBridge.CylinderBounds

/-! # ANNS III.3.12. The bounded solution operator for a single real frequency. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory


/-- Solve u' + k u = f by integrating from the decaying end. At
frequency zero the additive constant is fixed at the lower end. -/
def solve (k : ℝ) (f : ℝ → ℂ) (y : ℝ) :=
  if 0 ≤ k then lower k f y else -lower (-k) (fun s => f (-s)) (-y)

theorem solve_deriv (d : Decays f M) (k y : ℝ) :
    HasDerivAt (solve k f) (f y - k * solve k f y) y := by
  unfold solve
  by_cases hk : 0 ≤ k
  · simpa only [hk,↓reduceIte] using lower_deriv d hk y
  have t := ((lower_deriv d.reverse (neg_nonneg.mpr (le_of_not_ge hk)) (-y)).scomp y
    (hasDerivAt_id' y).neg).neg
  simpa only [hk,↓reduceIte,Function.comp_def,Complex.ofReal_neg,neg_neg,neg_mul,
    mul_neg,neg_smul,one_smul,Pi.neg_apply] using! t

theorem solve_norm (d : Decays f M) (k y : ℝ) : ‖solve k f y‖ ≤ 2*M := by
  unfold solve
  split_ifs with hk
  · exact lower_norm d hk _
  · rw [norm_neg]
    exact lower_norm d.reverse (neg_nonneg.mpr (le_of_not_ge hk)) _

theorem solve_mul (d : Decays f M) (k y : ℝ) : |k| * ‖solve k f y‖ ≤ M := by
  unfold solve
  split_ifs with hk
  · rw [abs_of_nonneg hk]
    exact lower_mul d hk _
  · rw [norm_neg,abs_of_neg (lt_of_not_ge hk)]
    exact lower_mul d.reverse (neg_nonneg.mpr (le_of_not_ge hk)) _

theorem solve_continuous (d : Decays f M) (k : ℝ) : Continuous (solve k f) :=
  continuous_iff_continuousAt.mpr fun y => (solve_deriv d k y).continuousAt

end Renormalization
end
end ANNS.ChapterIII.Dynamics
