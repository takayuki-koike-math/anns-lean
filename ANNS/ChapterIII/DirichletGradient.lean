module

public import ANNS.ChapterIII.RiemannMapTheorem

/-! # ANNS III.2.176. Real gradients as complex covectors. -/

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

/-- The complex encoding of a real covector, normalized to give the usual holomorphic
derivative on the real part. -/
def encode (L : ℂ →L[ℝ] ℝ) : ℂ := ⟨L 1, -L I⟩

def grad (u : ℂ → ℝ) (z : ℂ) : ℂ := encode (fderiv ℝ u z)

theorem eval_one (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v = v.re * L 1 + v.im * L I := by
  calc
    L v = L (v.re • (1:ℂ) + v.im • I) := congrArg L (by apply Complex.ext <;> simp)
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

theorem eval_encode (L : ℂ →L[ℝ] ℝ) (v : ℂ) : L v = (encode L * v).re := by
  rw [eval_one L v]
  simp only [encode,mul_re]
  ring

theorem eval_grad (u : ℂ → ℝ) (z v : ℂ) : fderiv ℝ u z v = (grad u z * v).re :=
  eval_encode _ _

theorem grad_re (hf : HasDerivAt f a z) : grad (fun y => (f y).re) z = a := by
  have h := reCLM.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)
  unfold grad
  rw [show (fun y => (f y).re) = reCLM ∘ f from rfl,h.fderiv]
  apply Complex.ext <;> simp [encode]

theorem grad_im (hf : HasDerivAt f a z) : grad (fun y => (f y).im) z = -I * a := by
  have h := imCLM.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)
  unfold grad
  rw [show (fun y => (f y).im) = imCLM ∘ f from rfl,h.fderiv]
  apply Complex.ext <;> simp [encode]

theorem grad_comp (hu : DifferentiableAt ℝ u (f z)) (hf : HasDerivAt f a z) :
    grad (u ∘ f) z = a * grad u (f z) := by
  have h := hu.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)
  unfold grad
  rw [h.fderiv]
  apply Complex.ext <;> simp [encode]
  · exact eval_one _ _
  · rw [eval_one _ (I * a)]
    simp

end Planar

end ANNS.ChapterIII.Uniformization
