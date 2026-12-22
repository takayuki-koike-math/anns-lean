module

public import ANNS.ChapterIII.UniformDirGradient

/-! # ANNS III.2.176. Linear, product, and chain rules for the global gradient. -/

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



theorem grad_congr (D : Surface A) (h : u =ᶠ[𝓝 x] v) : D.grad u x = D.grad v x := by
  have he := Planar.grad_congr (h.comp_tendsto ((D.c _).tendsto_symm (D.chosen x)))
  rw [grad,grad,localGrad,localGrad,he]

theorem grad_const (D : Surface A) (r : ℝ) (x : X) : D.grad (fun _ => r) x = 0 := by
  change Planar.grad (fun _ => r) (D.c (D.key x) x) / _ = 0
  rw [Planar.grad_const,zero_div]

theorem grad_out (D : Surface A) (h : x ∉ tsupport u) : D.grad u x = 0 :=
  (D.grad_congr (notMem_tsupport_iff_eventuallyEq.mp h)).trans (D.grad_const 0 x)

theorem C.diff (hu : D.C u x) (hi : x ∈ (D.c i).source) :
    DifferentiableAt ℝ (u ∘ (D.c i).symm) (D.c i x) := (hu.read hi).differentiableAt (by simp)

theorem grad_add (hu : D.C u x) (hv : D.C v x) :
    D.grad (u + v) x = D.grad u x + D.grad v x := by
  have e := D.chosen x
  simp only [grad,localGrad,Pi.add_comp,Planar.grad_add (hu.diff e) (hv.diff e),add_div]

theorem grad_sub (hu : D.C u x) (hv : D.C v x) :
    D.grad (u - v) x = D.grad u x - D.grad v x := by
  have e := D.chosen x
  simp only [grad,localGrad,Pi.sub_comp,Planar.grad_sub (hu.diff e) (hv.diff e),sub_div]

theorem grad_mul (hu : D.C u x) (hv : D.C v x) :
    D.grad (u * v) x = u x • D.grad v x + v x • D.grad u x := by
  have e := D.chosen x
  have h := Planar.grad_mul (hu.diff e) (hv.diff e)
  rw [Function.comp_apply,Function.comp_apply,(D.c _).left_inv e] at h
  unfold grad localGrad
  rw [show (u*v) ∘ (D.c (D.key x)).symm = (u ∘ (D.c (D.key x)).symm) *
    (v ∘ (D.c (D.key x)).symm) from rfl,h,add_div,smul_div_assoc,smul_div_assoc]

theorem grad_smul (hu : D.C u x) (r : ℝ) : D.grad (r • u) x = r • D.grad u x := by
  change D.grad ((fun _ => r) * u) x = _
  rw [grad_mul (C.const D r) hu,D.grad_const,smul_zero,add_zero]

theorem grad_real (hu : D.C u x) (hh : HasDerivAt h r (u x)) :
    D.grad (h ∘ u) x = r • D.grad u x := by
  have e := D.chosen x
  have hh' : HasDerivAt h r ((u ∘ (D.c (D.key x)).symm) (D.c (D.key x) x)) := by
    rwa [comp_apply,(D.c _).left_inv e]
  unfold grad localGrad
  rw [comp_assoc,Planar.grad_real (hu.diff e) hh',smul_div_assoc]

end Surface

end ANNS.ChapterIII.Uniformization
