module

public import ANNS.ChapterIII.AxisEvaluation

/-! # ANNS III.2.101. Restriction of the ambient test Hessian to an axis is the ordinary complex Laplacian with the ANNS normalization -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

open OneOne Plurisubharmonic.Representation

open Jet Levi InnerProductSpace OneVariable.Radial

def ray (j : Fin 2) (t : ℂ) := embed j (fun _ ↦ t)
def tangent (j : Fin 2) := embed j (e 0)

theorem ray_apply (j : Fin 2) (t : ℂ) : ray j t j = t := coord_embed _ _

theorem ray_eq (j : Fin 2) : ray j = Plurisubharmonic.line 0 (tangent j) := by
  funext t
  rw [ray,Plurisubharmonic.line,zero_add,tangent,← map_smul]
  apply congrArg (embed j)
  funext i
  rw [Subsingleton.elim i 0]
  simp [e]

theorem ray_smooth (j : Fin 2) : ContDiff ℝ ∞ (ray j) := by
  rw [ray_eq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

theorem ray_compact (j : Fin 2) (φ : Test plane) :
    HasCompactSupport (φ ∘ ray j) := by
  apply (φ.hasCompactSupport.isCompact.image (continuous_apply j)).of_isClosed_subset
    (isClosed_tsupport _)
  have ht : tsupport (φ ∘ ray j) ⊆ ray j ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage _ (ray_smooth j).continuous
  exact fun t hz ↦ ⟨ray j t,ht hz,ray_apply j t⟩

theorem lap_axis (j : Fin 2) (φ : Test plane) (t : ℂ) :
    Δ (φ ∘ ray j) t = 4 * contractTest (tangent j) φ (ray j t) := by
  have hf : ContDiffAt ℝ 2 (⇑φ) (ray j t) := φ.contDiff.contDiffAt.of_le (by simp)
  rw [contractTest_apply,← levi_matrix hf,levi_diag hf,ray_eq,
    laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  change sndD _ _ 1 1 + sndD _ _ Complex.I Complex.I = _
  rw [Lelong.complex_second_line,Lelong.complex_second_line,one_smul]
  ring

theorem log_real {n : ℕ} (i : Fin n) (z : H n) :
    realValue (logCoord i) z = Real.log (‖z i‖ ^ 2) := by
  unfold realValue logCoord Poles.single
  simp only [Function.comp_apply]
  split_ifs with h
  · simp [h]
  simp

theorem coord_integral (f : H 1 → ℂ) :
    (∫ z,f z) = ∫ t : ℂ, f (fun _ ↦ t) := by
  exact ((volume_preserving_funUnique (Fin 1) ℂ).symm).integral_comp' f |>.symm

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
