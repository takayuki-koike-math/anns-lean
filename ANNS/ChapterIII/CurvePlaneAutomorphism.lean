module

public import ANNS.ChapterIII.CurveInversionChart

/-! # ANNS III.2.178. An entire automorphism is affine and a free one acts by translation -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

variable (e : line.Biholo line)

theorem infinity_slope {z : ℂ} (h : z ≠ 0) :
    dslope (atInfinity e) 0 z = (slope e.e 0 z⁻¹)⁻¹ := by
  rw [dslope_of_ne _ h,slope_def_field,slope_def_field,infinity_zero,sub_zero,
    sub_zero,sub_zero,inv_div,atInfinity,div_eq_mul_inv (a:=(_ - _)⁻¹),mul_comm,div_eq_mul_inv]

theorem affine (z : ℂ) : e.e z = deriv e.e 0 * z + e.e 0 := by
  have ht : Tendsto (dslope (atInfinity e) 0) (cocompact ℂ) (𝓝 (deriv e.e 0)⁻¹) := by
    rw [← cobounded_eq_cocompact]
    apply ((((plane_diff e 0).hasDerivAt.tendsto_slope).inv₀ (plane_nonzero e 0)).comp
      tendsto_inv₀_cobounded').congr'
    filter_upwards [tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with w hw
    exact (infinity_slope e (z:=w) (fun he => hw (by simp [he]))).symm
  have hd : Differentiable ℂ (dslope (atInfinity e) 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
      (infinity_diff e).differentiableOn)
  by_cases hz : z = 0
  · simp [hz]
  have h := hd.apply_eq_of_tendsto_cocompact z⁻¹ ht
  rw [infinity_slope e (inv_ne_zero hz),inv_inv,_root_.inv_inj,
    slope_def_field,sub_zero,div_eq_iff hz] at h
  exact sub_eq_iff_eq_add.mp h

theorem translation_of_free (h : ∀ z : ℂ,e.e z ≠ z) (z : ℂ) :
    e.e z = z + e.e 0 := by
  have hd : deriv e.e 0 = 1 := by
    by_contra hc
    apply h (e.e 0 / (1 - deriv e.e 0))
    rw [affine]
    field_simp [sub_ne_zero.mpr (Ne.symm hc)]
    ring
  rw [affine,hd,one_mul]

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
