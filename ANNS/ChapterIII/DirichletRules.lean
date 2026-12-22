module

public import ANNS.ChapterIII.DirichletGradient

/-! # ANNS III.2.176. Differential identities for the encoded gradient. -/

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

theorem grad_congr (he : u =ᶠ[𝓝 z] v) : grad u z = grad v z := by
  rw [grad,grad,he.fderiv_eq]

theorem grad_const (c : ℝ) (z : ℂ) : grad (fun _ => c) z = 0 := by
  apply Complex.ext <;> simp [grad,encode]

theorem grad_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    grad (u + v) z = grad u z + grad v z := by
  unfold grad
  rw [fderiv_add hu hv]
  apply Complex.ext <;> simp [encode,add_comm]

theorem grad_sub (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    grad (u - v) z = grad u z - grad v z := by
  unfold grad
  rw [fderiv_sub hu hv]
  apply Complex.ext <;> simp [encode,sub_eq_add_neg,add_comm]

theorem grad_mul (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    grad (u * v) z = u z • grad v z + v z • grad u z := by
  unfold grad
  rw [fderiv_mul hu hv]
  apply Complex.ext <;> simp [encode,add_comm]

theorem grad_real (hu : DifferentiableAt ℝ u z) (hh : HasDerivAt h r (u z)) :
    grad (h ∘ u) z = r • grad u z := by
  have hf := hh.hasFDerivAt.comp z hu.hasFDerivAt
  unfold grad
  rw [hf.fderiv]
  apply Complex.ext <;> simp [encode,mul_comm]

theorem cont_grad (hu : ContDiffAt ℝ ∞ u z) : ContDiffAt ℝ ∞ (grad u) z := by
  have h := hu.fderiv_right (m:=∞) (by simp)
  have he : grad u = fun w => ((fderiv ℝ u w 1 : ℝ) : ℂ) - (fderiv ℝ u w I : ℝ) * I := by
    funext w
    apply Complex.ext <;> simp [grad,encode]
  rw [he]
  exact (ofRealCLM.contDiff.contDiffAt.comp _ (h.clm_apply contDiffAt_const)).sub
    ((ofRealCLM.contDiff.contDiffAt.comp _ (h.clm_apply contDiffAt_const)).mul contDiffAt_const)

end Planar

end ANNS.ChapterIII.Uniformization
