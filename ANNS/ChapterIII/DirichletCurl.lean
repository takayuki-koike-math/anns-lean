module

public import ANNS.ChapterIII.DirichletParts

/-! # ANNS III.2.176. The imaginary part of the Dirichlet pairing vanishes on compact tests. -/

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

theorem integrable_mixed (hu : ∀ z ∈ tsupport v,ContDiffAt ℝ ∞ u z)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (a b : ℂ) :
    Integrable (fun z => direction u a z * direction v b z) := by
  apply product_integrable _ (smooth_partial hv b).continuous (hk.fderiv_apply ℝ b)
  exact fun z hz => ((hu _ (tsupport_fderiv_apply_subset ℝ b hz)).fderiv_right
    (m:=∞) (by simp)).continuousAt.clm_apply continuousAt_const

theorem by_parts (hu : ∀ z ∈ tsupport v,ContDiffAt ℝ ∞ u z)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (a b : ℂ) :
    ∫ z, direction u a z * direction v b z = -∫ z, u z * direction (direction v b) a z :=
  part (fun z hz => hu z (tsupport_fderiv_apply_subset ℝ b hz))
    (smooth_partial hv b) (hk.fderiv_apply ℝ b) a

theorem curl (hu : ∀ z ∈ tsupport v,ContDiffAt ℝ ∞ u z)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    Integrable (fun z => (grad u z * conj (grad v z)).im) ∧
    (∫ z, (grad u z * conj (grad v z)).im) = 0 := by
  have he : (fun z => (grad u z * conj (grad v z)).im) =
      (fun z => direction u 1 z * direction v I z - direction u I z * direction v 1 z) := by
    funext z
    simp [Complex.mul_im,grad,encode,direction,sub_eq_add_neg]
  have h₁ := integrable_mixed hu hv hk 1 I
  have h₂ := integrable_mixed hu hv hk I 1
  rw [he]
  refine ⟨h₁.sub h₂,?_⟩
  rw [integral_sub h₁ h₂,by_parts hu hv hk,by_parts hu hv hk,sub_eq_zero]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => congrArg (u z * ·) (mixed hv z 1 I))

end Planar

end ANNS.ChapterIII.Uniformization
