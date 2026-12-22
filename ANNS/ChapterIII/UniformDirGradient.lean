module

public import ANNS.ChapterIII.UniformDirCalculus
public import ANNS.ChapterIII.DirichletRules
public import ANNS.ChapterIII.UniformDirIntegral

/-! # ANNS III.2.176. The measurable unit frame and gradient under a holomorphic change of coordinates. -/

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


/-- The covector in ordinary coordinates, before dividing by the square root of the density. -/
def localGrad (D : Surface A) (i : X) (u : X → ℝ) (x : X) :=
  Planar.grad (u ∘ (D.c i).symm) (D.c i x)

def scale (D : Surface A) (i x : X) : ℝ := Real.sqrt (D.ρ i (D.c i x))

def grad (D : Surface A) (u : X → ℝ) (x : X) : ℂ :=
  D.localGrad (D.key x) u x / (D.scale (D.key x) x : ℂ)

/-- Change from a given local trivialization to the selected unit frame. -/
def frame (D : Surface A) (i x : X) : ℂ :=
  jac D.b (D.key x) i x / (D.scale (D.key x) x : ℂ)

theorem scale_pos (hi : x ∈ (D.c i).source) : 0 < D.scale i x :=
  Real.sqrt_pos.mpr (pos ((D.c i).map_source hi))

theorem scale_sq (hi : x ∈ (D.c i).source) : D.scale i x ^ 2 = D.ρ i (D.c i x) :=
  Real.sq_sqrt (pos ((D.c i).map_source hi)).le

theorem frame_ne (hi : x ∈ (D.c i).source) : D.frame i x ≠ 0 :=
  div_ne_zero (jac_ne (D.chosen x) hi) (Complex.ofReal_ne_zero.mpr (scale_pos (D.chosen x)).ne')

theorem frame_sq (hi : x ∈ (D.c i).source) :
    D.ρ i (D.c i x) * ‖D.frame i x‖ ^ 2 = 1 := by
  have h := D.chosen x
  rw [frame,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,scale_sq h,← mul_div_assoc,
    mul_comm,← change h hi]
  exact div_self (pos ((D.c _).map_source h)).ne'

theorem transform (hi : x ∈ (D.c i).source) (hj : x ∈ (D.c j).source) (hu : D.C u x) :
    D.localGrad i u x = jac D.b i j x * D.localGrad j u x := by
  have hd := TranslationCurve.derivative hi hj
  have he : (D.c j ∘ (D.c i).symm) (D.c i x) = D.c j x := by simp [(D.c i).left_inv hi]
  have hh : DifferentiableAt ℝ (u ∘ (D.c j).symm) ((D.c j ∘ (D.c i).symm) (D.c i x)) := by
    rw [he]
    exact (hu.read hj).differentiableAt (by simp)
  have h := Planar.grad_comp hh hd
  rw [he] at h
  refine (Planar.grad_congr ?_).trans h
  filter_upwards [((D.c i).tendsto_symm hi).eventually ((D.c j).eventually_left_inverse hj)] with z hz
  exact congrArg u hz.symm

theorem grad_eq (hi : x ∈ (D.c i).source) (hu : D.C u x) :
    D.grad u x = D.frame i x * D.localGrad i u x := by
  rw [grad,frame,transform (D.chosen x) hi hu]
  ring

theorem grad_chart (hz : z ∈ (D.c i).target) (hu : D.C u ((D.c i).symm z)) :
    D.grad u ((D.c i).symm z) =
    D.frame i ((D.c i).symm z) * Planar.grad (u ∘ (D.c i).symm) z := by
  rw [grad_eq ((D.c i).map_target hz) hu,localGrad,(D.c i).right_inv hz]

end Surface

end ANNS.ChapterIII.Uniformization
