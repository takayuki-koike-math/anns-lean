module

public import ANNS.ChapterI.RadialLog
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The two real directions in mathlib's complex-plane Laplacian
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}

def D (e : ℂ) (f : ℂ → E) (x : ℂ) := fderiv ℝ f x e

theorem D_smooth (hf : ContDiff ℝ ∞ f) (e : ℂ) : ContDiff ℝ ∞ (D e f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem second_at (hf : ContDiffAt ℝ ∞ f z) (e : ℂ) :
    D e (D e f) z = iteratedFDeriv ℝ 2 f z ![e,e] := by
  have h := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e' := (h.clm_apply (hasFDerivAt_const e z (𝕜 := ℝ))).fderiv
  unfold D
  rw [e',iteratedFDeriv_two_apply]
  simp

theorem lap_at (hf : ContDiffAt ℝ ∞ f z) :
    Δ f z = D 1 (D 1 f) z + D Complex.I (D Complex.I f) z := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane,second_at hf,second_at hf]

theorem lap_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Δ f) := by
  rw [show Δ f = D 1 (D 1 f) + D Complex.I (D Complex.I f) from
    funext fun _ ↦ lap_at hf.contDiffAt]
  exact (D_smooth (D_smooth hf _) _).add (D_smooth (D_smooth hf _) _)

theorem tsupport_D (e : ℂ) (f : ℂ → E) : tsupport (D e f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ e

theorem tsupport_lap (hf : ContDiff ℝ ∞ f) : tsupport (Δ f) ⊆ tsupport f := by
  rw [show Δ f = D 1 (D 1 f) + D Complex.I (D Complex.I f) from
    funext fun _ ↦ lap_at hf.contDiffAt]
  exact (tsupport_add _ _).trans (union_subset
    ((tsupport_D _ _).trans (tsupport_D _ _)) ((tsupport_D _ _).trans (tsupport_D _ _)))

/-- Squared radial variable. -/
def sqr (c z : ℂ) := ‖z-c‖ ^ 2

theorem sqr_eq (c z : ℂ) : sqr c z = (z.re - c.re)^2 + (z.im - c.im)^2 := by
  rw [sqr,Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

@[fun_prop] theorem sqr_smooth (c : ℂ) : ContDiff ℝ ∞ (sqr c) := by
  simp only [show sqr c = fun z ↦ (z.re - c.re)^2 + (z.im - c.im)^2 from funext (sqr_eq c)]
  exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
    ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)

def dot (e c z : ℂ) := (z.re - c.re) * e.re + (z.im - c.im) * e.im

theorem D_sqr (e c z : ℂ) : D e (sqr c) z = 2 * dot e c z := by
  have hr := (Complex.reCLM.hasFDerivAt (x := z)).sub_const c.re
  have hi := (Complex.imCLM.hasFDerivAt (x := z)).sub_const c.im
  rw [D,show sqr c = fun z ↦ (Complex.reCLM z - c.re)^2 + (Complex.imCLM z - c.im)^2 from funext (sqr_eq c),
    ((hr.pow 2).fun_add (hi.pow 2)).fderiv]
  simp [dot]
  ring

theorem dot_deriv (e c z : ℂ) :
    HasFDerivAt (dot e c) (e.re • Complex.reCLM + e.im • Complex.imCLM) z := by
  have hr := (Complex.reCLM.hasFDerivAt (x := z)).sub_const c.re
  have hi := (Complex.imCLM.hasFDerivAt (x := z)).sub_const c.im
  convert! (hr.mul_const e.re).add (hi.mul_const e.im) using 1

end Radial

end ANNS.OneVariable
