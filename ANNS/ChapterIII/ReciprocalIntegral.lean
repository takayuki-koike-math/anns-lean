module

public import ANNS.ChapterIII.ProjectiveInfinity
public import ANNS.ChapterIII.PlaneMass
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # ANNS III.2.23. Inversion of the complex plane and the real Jacobian on the chart overlap -/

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

def punctured : Set ℂ := {z | z ≠ 0}

theorem full : ∀ᵐ z : ℂ, z ∈ punctured := by simp [ae_iff,punctured]

theorem inversion_image : Inv.inv '' punctured = punctured := by
  ext z
  exact ⟨by rintro ⟨u,hu,rfl⟩; exact inv_ne_zero hu,
    fun hz ↦ ⟨z⁻¹,inv_ne_zero hz,inv_inv z⟩⟩

theorem inversion_jacobian {z : ℂ} (hz : z ≠ 0) :
    |(fderiv ℝ Inv.inv z).det| = ‖z‖⁻¹ ^ 4 := by
  let T := ContinuousLinearMap.toSpanSingleton ℂ (-(z^2)⁻¹)
  have ht : HasFDerivAt Inv.inv T z := (hasDerivAt_inv hz).hasFDerivAt
  have he : (fderiv ℝ Inv.inv z).det = ‖T.det‖^2 := by
    rw [(ht.restrictScalars ℝ).fderiv]
    change LinearMap.det (T.toLinearMap.restrictScalars ℝ) = ‖T.det‖ ^ 2
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq]
  rw [he,abs_of_nonneg (_root_.sq_nonneg _),show T.det = -(z^2)⁻¹ from
    ContinuousLinearMap.det_toSpanSingleton _,norm_neg,norm_inv,norm_pow,← inv_pow,← pow_mul]

theorem inversion_diff : ∀ x ∈ punctured,
    HasFDerivWithinAt Inv.inv (fderiv ℝ Inv.inv x) punctured x :=
  fun _ hx ↦ ((hasDerivAt_inv hx).hasFDerivAt.restrictScalars ℝ).differentiableAt
    |>.hasFDerivAt.hasFDerivWithinAt

theorem inversion_integral (g : ℂ → ℝ) :
    (∫ x, g x) = ∫ x : ℂ, ‖x‖⁻¹ ^ 4 * g x⁻¹ := by
  have e := integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
    (show MeasurableSet punctured from (measurableSet_singleton (0 : ℂ)).compl)
    inversion_diff inv_injective.injOn g
  rw [inversion_image,Measure.restrict_eq_self_of_ae_mem full] at e
  refine e.trans (integral_congr_ae ?_)
  filter_upwards [full] with x hx
  rw [smul_eq_mul,inversion_jacobian hx]

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
