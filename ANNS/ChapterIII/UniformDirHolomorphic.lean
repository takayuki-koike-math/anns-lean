module

public import ANNS.ChapterIII.UniformDirAlgebra

/-! # ANNS III.2.176. Cauchy–Riemann equations and Jacobian of a holomorphic function. -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : X → ℝ} {h : ℝ → ℝ} {l : X → E}


theorem frame_chart (hz : z ∈ (D.c i).target) :
    D.ρ i z * ‖D.frame i ((D.c i).symm z)‖ ^ 2 = 1 := by
  have h := frame_sq ((D.c i).map_target hz)
  rwa [(D.c i).right_inv hz] at h

theorem jacobian (hz : z ∈ (D.c i).target) (h : A.Good F ((D.c i).symm z)) :
    D.ρ i z * ‖D.grad (fun y => (F y).re) ((D.c i).symm z)‖ ^ 2 =
      ‖deriv (F ∘ (D.c i).symm) z‖ ^ 2 := by
  have hh := (good_chart_iff ((D.c i).map_target hz)).mp h
  rw [(D.c i).right_inv hz] at hh
  rw [grad_chart hz (D.analytic h).re,norm_mul,mul_pow,← mul_assoc,frame_chart hz,one_mul]
  exact congrArg (fun a : ℂ => ‖a‖ ^ 2) (Planar.grad_re hh.differentiableAt.hasDerivAt)

theorem cr (D : Surface A) (h : A.Good F x) :
    D.grad (fun y => (F y).im) x = -Complex.I * D.grad (fun y => (F y).re) x := by
  have hx := D.center x
  have hh := ((good_chart_iff hx).mp h).differentiableAt.hasDerivAt
  rw [grad_eq hx (D.analytic h).im,grad_eq hx (D.analytic h).re,localGrad,localGrad]
  change _ * Planar.grad (fun z => ((F ∘ (D.c x).symm) z).im) _ =
    _ * (_ * Planar.grad (fun z => ((F ∘ (D.c x).symm) z).re) _)
  rw [Planar.grad_im hh,Planar.grad_re hh]
  ring

theorem frame_coord (hi : x ∈ (D.c i).source) :
    D.frame i x = D.grad (fun y => (D.c i y).re) x := by
  rw [grad_eq hi (D.analytic (TranslationCurve.chart_good hi)).re,localGrad]
  have he : ((fun y => (D.c i y).re) ∘ (D.c i).symm) =ᶠ[𝓝 (D.c i x)] Complex.re :=
    ((D.c i).eventually_right_inverse ((D.c i).map_source hi)).mono fun _ h => congrArg Complex.re h
  rw [Planar.grad_congr he,show Planar.grad Complex.re (D.c i x) = 1 from
    Planar.grad_re (hasDerivAt_id' (D.c i x)),mul_one]

end Surface

end ANNS.ChapterIII.Uniformization
