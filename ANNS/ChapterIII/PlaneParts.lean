module

public import ANNS.ChapterIII.ChartIntegrability
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # ANNS III.2.25. An integral of a compactly supported derivative on the complex plane -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

open MeasureTheory

open Bidegree Bidegree.WithFrame Presentation
set_option maxRecDepth 4096

theorem plane_derivative {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : ℂ) : Integrable (fun z ↦ fderiv ℝ f z v) ∧ (∫ z, fderiv ℝ f z v) = 0 := by
  have ht : Continuous (fun z ↦ fderiv ℝ f z v) :=
    (hf.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hi : Integrable (fun z ↦ fderiv ℝ f z v) := ht.integrable_of_hasCompactSupport
    ((hc.fderiv ℝ).comp_left (g := fun a : ℂ →L[ℝ] ℂ ↦ a v) rfl)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := MeasureTheory.volume)
    (f := f) (g := fun _ : ℂ ↦ (1:ℂ)) (v := v)
    (by simp only [mul_one]; exact hi) (by simp)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun z _ ↦ hf.differentiable (by simp) z) (fun _ _ ↦ differentiableAt_const _)
  exact ⟨hi,by simpa using he.symm⟩

variable {U : Opens (H 1)}

theorem directional_integral (hu : ∀ x, x ∈ U) (a : Scalar U)
    (hc : HasCompactSupport (a.val ∘ lineHomeo)) (v : ℂ) :
    Integrable (fun z ↦ (direction U (lineMap v) a).val (lineHomeo z)) ∧
      (∫ z, (direction U (lineMap v) a).val (lineHomeo z)) = 0 := by
  have hf : ContDiff ℝ ∞ a.val := contDiff_iff_contDiffAt.mpr fun x ↦ scalar_smooth a (hu x)
  have he : (fun z ↦ (direction U (lineMap v) a).val (lineHomeo z)) =
      fun z ↦ fderiv ℝ (a.val ∘ lineMap) z v := by
    funext z
    rw [(direction_eq a _ (hu _)).self_of_nhds,fderiv_comp z
      (scalar_diff _ (hu _)) lineMap.differentiableAt,lineMap.fderiv]
    rfl
  rw [he]
  exact plane_derivative (hf.comp lineMap.contDiff) hc v

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
