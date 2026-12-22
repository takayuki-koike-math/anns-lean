module

public import ANNS.ChapterIII.UniformDirHolomorphic

/-! # ANNS III.2.176. Jacobian chain rule and a quadratic lower bound with unit constant. -/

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

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

theorem grad_pullback (hf : A.Good F x) {g : ℂ → ℝ} (hg : ContDiffAt ℝ ∞ g (F x)) :
    D.grad (g ∘ F) x = Planar.grad g (F x) * D.grad (fun y => (F y).re) x := by
  have hx := D.center x
  let e := D.c x
  have hh := ((good_chart_iff hx).mp hf).differentiableAt.hasDerivAt
  have h : DifferentiableAt ℝ g ((F ∘ e.symm) (e x)) := by
    rw [comp_apply,e.left_inv hx]
    exact hg.differentiableAt (by simp)
  rw [grad_eq hx ((D.analytic hf).comp hg),grad_eq hx (D.analytic hf).re,localGrad,localGrad]
  change D.frame x x * Planar.grad (g ∘ F ∘ e.symm) (e x) =
    _ * (_ * Planar.grad (fun z => ((F ∘ e.symm) z).re) _)
  rw [Planar.grad_comp h hh,Planar.grad_re hh,comp_apply,e.left_inv hx]
  ring

open Complex

theorem wedge_pullback (a b : ℂ) (t : ℝ) :
    -(t • (-I * a) * conj (b * a)).im = t * b.re * ‖a‖^2 := by
  rw [← normSq_eq_norm_sq,normSq_apply]
  simp [mul_im,mul_re]
  ring

theorem wedge_lower (a b : ℂ) (s t : ℝ) (h : s*t ∈ Icc (0:ℝ) 1) :
    0 ≤ -(t • (-I * a) * conj (s • (a + b))).im + ‖b‖^2 := by
  have hl : 0 ≤ a.re * (a.re + b.re) + a.im * (a.im + b.im) + ‖b‖^2 := by
    rw [← normSq_eq_norm_sq,normSq_apply]
    nlinarith [sq_nonneg (a.re + b.re),sq_nonneg (a.im + b.im),
      sq_nonneg a.re,sq_nonneg a.im,sq_nonneg b.re,sq_nonneg b.im]
  convert add_nonneg (mul_nonneg h.1 hl) (mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg ‖b‖)) using 1
  simp [mul_im,mul_re]
  ring

end Surface

end ANNS.ChapterIII.Uniformization
