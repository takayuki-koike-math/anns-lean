module

public import ANNS.ChapterIII.PlaneCurveOrientation
public import ANNS.ChapterIII.TautologicalFrame
public import ANNS.ChapterIII.AdjunctionJacobian

/-! # ANNS Exercise III.3. The radial column and the Jacobian of a change of affine coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

variable {i j : Ind} {z : H 2} {x : Plane}

abbrev change (i j : Ind) := (localMap (pivot i)).symm.trans (localMap (pivot j))

abbrev radial (i j : Ind) := lead (pivot j) ∘ normalizedVec i

theorem radial_ne (h : point (pivot i) z ∈ (localMap (pivot j)).source) :
    radial i j z ≠ 0 := (mem_chartDomain_mk _ _ _).mp h

theorem normalized_change (h : radial i j z ≠ 0) :
    normalizedVec i z = radial i j z • normalizedVec j (change i j z) := by
  apply (pivot j).injective
  rw [map_smul]
  change _ = radial i j z • (pivot j) ((pivot j).symm (1,ratios (pivot j) (point (pivot i) z)))
  rw [ContinuousLinearEquiv.apply_symm_apply,point,ratios_mk]
  apply Prod.ext
  · exact (mul_one (radial i j z)).symm
  · exact (smul_inv_smul₀ h (rest (pivot j) (normalizedVec i z))).symm

theorem slope_change (h : point (pivot i) z ∈ (localMap (pivot j)).source) (v : H 2) :
    slope i v =
      lead (pivot j) (slope i v) • normalizedVec j (change i j z) +
      radial i j z • slope j (fderiv ℂ (change i j) z v) := by
  have d : AnalyticAt ℂ (change i j) z :=
    ratio_analytic (pivot j) (vector_ne (pivot i)) (vector_analytic _ z) h
  have b := (lead (pivot j)).hasFDerivAt.comp z (normalize_derivative i z)
  have a := (normalize_derivative j (change i j z)).comp z d.differentiableAt.hasFDerivAt
  have e : normalizedVec i =ᶠ[𝓝 z] radial i j • (normalizedVec j ∘ change i j) := by
    filter_upwards [b.continuousAt.eventually_ne (radial_ne h)] with w hw
    exact normalized_change (i:=i) (j:=j) hw
  have g := (normalize_derivative i z).unique ((b.smul a).congr_of_eventuallyEq e)
  exact (congrArg (fun f : H 2 →L[ℂ] H 3 => f v) g).trans (add_comm _ _)

theorem radial_jacobian (h : point (pivot i) z ∈ (localMap (pivot j)).source)
    (v w : H 2) :
    sign i * Adjunction.area v w =
      radial i j z ^ 3 * (sign j *
        Adjunction.area (fderiv ℂ (change i j) z v) (fderiv ℂ (change i j) z w)) := by
  rw [← signed_area,normalized_change (radial_ne h),slope_change h v,slope_change h w,
    triple_change,signed_area]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
