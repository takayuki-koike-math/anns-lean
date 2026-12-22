module

public import ANNS.ChapterIII.DirichletRules

/-! # ANNS III.2.176. Integration by parts with one compact factor and one locally smooth factor. -/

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

theorem product_integrable (hu : ∀ z ∈ tsupport v, ContinuousAt u z)
    (hv : Continuous v) (hk : HasCompactSupport v) : Integrable (fun z => u z * v z) := by
  have hc : Continuous (fun z => u z * v z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases h : z ∈ tsupport v
    · exact (hu z h).mul hv.continuousAt
    apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [hy]
  exact hc.integrable_of_hasCompactSupport (hk.mul_left (f:=u))

theorem part (hu : ∀ z ∈ tsupport v,ContDiffAt ℝ ∞ u z)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (a : ℂ) :
    ∫ z, fderiv ℝ u z a * v z = -∫ z, u z * fderiv ℝ v z a := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=MeasureTheory.volume) (f:=u) (g:=v) (v:=a)
    (product_integrable (fun z hz => (((hu _ hz).fderiv_right (m:=∞) (by simp)).continuousAt.clm_apply
      continuousAt_const)) hv.continuous hk)
    (product_integrable (fun z hz => (hu z (tsupport_fderiv_apply_subset ℝ a hz)).continuousAt)
      ((hv.fderiv_right (m:=∞) (by simp)).continuous.clm_apply continuous_const) (hk.fderiv_apply ℝ a))
    (product_integrable (fun z hz => (hu z hz).continuousAt) hv.continuous hk)
    (fun z hz => (hu z hz).differentiableAt (by simp)) (fun z _ => hv.differentiable (by simp) z)
  rw [h,neg_neg]

def direction (v : ℂ → ℝ) (a : ℂ) (z : ℂ) : ℝ := fderiv ℝ v z a

theorem smooth_partial (hv : ContDiff ℝ ∞ v) (a : ℂ) : ContDiff ℝ ∞ (direction v a) :=
  (hv.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem mixed (hv : ContDiff ℝ ∞ v) (z a b : ℂ) :
    direction (direction v b) a z = direction (direction v a) b z := by
  have hd := (hv.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  unfold direction
  rw [fderiv_clm_apply hd (differentiableAt_const _),fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hv.contDiffAt.isSymmSndFDerivAt (x:=z) (by simp)).eq a b

end Planar

end ANNS.ChapterIII.Uniformization
