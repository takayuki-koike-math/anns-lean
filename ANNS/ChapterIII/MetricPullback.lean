module

public import ANNS.ChapterIII.MovingFrame

/-! # ANNS III.1.8–9. Matrix and differential of the pullback by a holomorphic map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

def jacobian (F : H n → H n) (z : H n) : Mat n :=
  LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap

def pullMetric (a : H n → Mat n) (F : H n → H n) (z : H n) : Mat n :=
  pull (a (F z)) (jacobian F z)

theorem h_pullMetric (a : H n → Mat n) (F : H n → H n) (z u v : H n) :
    h (pullMetric a F z) u v = h (a (F z)) (fderiv ℂ F z u) (fderiv ℂ F z v) := by
  rw [pullMetric,h_pull,jacobian,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  rfl

theorem pullMetric_apply (a : H n → Mat n) (F : H n → H n) (z : H n) (i j : Fin n) :
    pullMetric a F z i j = h (a (F z)) (fderiv ℂ F z (e i)) (fderiv ℂ F z (e j)) := by
  rw [← h_e (pullMetric a F z) i j,h_pullMetric]

variable {F : H n → H n} {z : H n}

theorem smooth_pull (ha : Smooth a (F z)) (hf : AnalyticAt ℂ F z) :
    Smooth (pullMetric a F) z := by
  have hc (i k : Fin n) :
      ContDiffAt ℝ ∞ (fun y ↦ fderiv ℂ F y (e i) k) z := by
    have hd : ContDiffAt ℂ ∞ (fun y ↦ fderiv ℂ F y (e i)) z :=
      hf.fderiv.contDiffAt.clm_apply contDiffAt_const
    exact (contDiffAt_pi.mp hd k).restrict_scalars ℝ
  intro i j
  simp only [pullMetric_apply,hs]
  apply ContDiffAt.sum
  intro k _
  apply ContDiffAt.sum
  intro l _
  exact (((ha k l).comp z (hf.contDiffAt.restrict_scalars ℝ)).mul (hc i k)).mul
    (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z (hc j l))

theorem real_pull (hr : RealNear a (F z)) (hf : ContinuousAt F z) :
    RealNear (pullMetric a F) z := by
  filter_upwards [hf.eventually hr] with y hy
  apply Matrix.ext
  intro i j
  rw [conjTranspose_apply,pullMetric_apply,pullMetric_apply]
  exact (h_symm hy _ _).symm

theorem jet_pull (ha : Smooth a (F z)) (hf : AnalyticAt ℂ F z) (u v w : H n) :
    jet (pullMetric a F) z u v w =
      jet a (F z) (fderiv ℂ F z u) (fderiv ℂ F z v) (fderiv ℂ F z w) +
      h (a (F z)) (fderiv ℂ (fderiv ℂ F) z u v) (fderiv ℂ F z w) := by
  rw [← D_h (smooth_pull ha hf)]
  simp only [h_pullMetric]
  have hd (v : H n) : DifferentiableAt ℂ (fun y ↦ fderiv ℂ F y v) z :=
    hf.fderiv.differentiableAt.clm_apply (differentiableAt_const _)
  rw [D_frame ha hf.differentiableAt (hd v) (hd w),fderiv_clm_apply hf.fderiv.differentiableAt
    (differentiableAt_const v)]
  simp

end ANNS.ChapterIII.NormalCoordinates
