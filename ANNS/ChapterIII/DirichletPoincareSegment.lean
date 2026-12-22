module

public import ANNS.ChapterIII.DirichletPoincareSquare

/-! # ANNS III.2.176. The Dirichlet estimate along a segment. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open MeasureTheory Complex
open scoped ContDiff ENNReal

namespace Planar

variable {u v : ℂ → ℝ} {h : ℝ → ℝ}

namespace Poincare


def segment (x y : ℂ) (t : ℝ) := x + t • y

def energy (u : ℂ → ℝ) (z : ℂ) := ‖grad u z‖ ^ 2

theorem energy_cont (hu : ContDiff ℝ ∞ u) : Continuous (energy u) :=
  (continuous_iff_continuousAt.mpr fun _ => (cont_grad hu.contDiffAt).continuousAt).norm.pow 2

theorem along (hu : ContDiff ℝ ∞ u) (x y : ℂ) :
    (u (x+y) - u x)^2 ≤ ‖y‖ ^ 2 * ∫ t in Icc (0:ℝ) 1, energy u (segment x y t) := by
  let v (t : ℝ) := fderiv ℝ u (segment x y t) y
  have hc : Continuous (segment x y) := continuous_const.add (continuous_id.smul continuous_const)
  have hv : Continuous v := ((hu.fderiv_right (m:=∞) (by simp)).continuous.comp hc).clm_apply
    continuous_const
  have he : (∫ t in Icc (0:ℝ) 1,v t) = u (x+y) - u x := by
    have d (t : ℝ) : HasDerivAt (u ∘ segment x y) (v t) t := by
      have h : HasDerivAt (segment x y) y t := by
        have hd := ((hasDerivAt_id' t).smul_const y).const_add x
        rw [one_smul] at hd
        exact hd
      exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (hv.intervalIntegrable _ _)]
    simp [segment]
  rw [← he]
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
  have hμ : μ.real univ = 1 := by simp [μ,Measure.real]
  refine le_trans (square_one hμ hv.continuousOn.integrableOn_Icc
    (hv.pow 2).continuousOn.integrableOn_Icc) ?_
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hv.pow 2).continuousOn.integrableOn_Icc
    (continuous_const.mul ((energy_cont hu).comp hc)).continuousOn.integrableOn_Icc measurableSet_Icc
  intro t _
  change (fderiv ℝ u _ y) ^ 2 ≤ ‖y‖ ^ 2 * ‖grad u (segment x y t)‖ ^ 2
  rw [eval_grad,← sq_abs]
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) 2) ?_
  rw [norm_mul,mul_pow,mul_comm]

end Poincare

end Planar

end ANNS.ChapterIII.Uniformization
