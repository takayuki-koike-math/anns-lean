module

public import ANNS.ChapterI.NativeIdentityFlatConstants
public import ANNS.ChapterI.ScalarPrimalForms
public import ANNS.ChapterI.ScalarChartRegularity
public import ANNS.ChapterI.ChartScalarReconstruction

/-! # Identity-transition native rank-one sections are scalar tangent forms

This identification uses the actual tangent fibers and evaluates the single
coefficient. In every original native chart it agrees with scalar coordinates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.NativeIdentityFlat
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    {p : ℕ}

local instance nativeIdentityScalarTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance nativeIdentityScalarTangentSpace (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

def toScalarSection (η : Primal.Section (E := E) (B := c.NativeFiber (F := Fin 1 → ℂ) hc) p) :
    ManifoldExteriorDerivative.Section (E := E) (M := M) p :=
  fun x ↦ ScalarPrimalForms.formEquiv _ _ (η x)

def fromScalarSection (η : ManifoldExteriorDerivative.Section (E := E) (M := M) p) :
    Primal.Section (E := E) (B := c.NativeFiber (F := Fin 1 → ℂ) hc) p :=
  fun x ↦ (ScalarPrimalForms.formEquiv _ _).symm (η x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem toScalar_fromScalar (η : ManifoldExteriorDerivative.Section (E := E) (M := M) p) :
    toScalarSection c hc (fromScalarSection c hc η)=η :=
  funext (fun x ↦ (ScalarPrimalForms.formEquiv _ _).apply_symm_apply (η x))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem fromScalar_toScalar (η : Primal.Section (E := E) (B := c.NativeFiber (F := Fin 1 → ℂ) hc) p) :
    fromScalarSection c hc (toScalarSection c hc η)=η :=
  funext (fun x ↦ (ScalarPrimalForms.formEquiv _ _).symm_apply_apply (η x))

include ht in
theorem scalar_coordinate (η : Primal.Section (E := E) (B := c.NativeFiber (F := Fin 1 → ℂ) hc) p)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    ManifoldExteriorDerivative.coordinate (A.chart j) (toScalarSection c hc η) y=
      ScalarPrimalForms.formEquiv E (Fin p) (Primal.coordinate A η j y) := by
  ext v
  change (η ((A.chart j).symm y) (fun i ↦ ChartTangentMaps.inverseTangent (A.chart j) y (v i))) 0=
    (((trivializationAt (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc) (A.point j)).continuousLinearMapAt ℂ
      ((A.chart j).symm y)) (η ((A.chart j).symm y)
        (fun i ↦ ChartTangentMaps.inverseTangent (A.chart j) y (v i)))) 0
  rw [trivialization_identity c hc A ht j _ ((A.chart j).map_target hy)]

include ht in
theorem native_coordinate_fromScalar (η : ManifoldExteriorDerivative.Section (E := E) (M := M) p)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    Primal.coordinate A (fromScalarSection c hc η) j y=
      (ScalarPrimalForms.formEquiv E (Fin p)).symm (ManifoldExteriorDerivative.coordinate (A.chart j) η y) := by
  apply (ScalarPrimalForms.formEquiv E (Fin p)).injective
  rw [← scalar_coordinate c hc A ht _ j hy,toScalar_fromScalar,ContinuousLinearEquiv.apply_symm_apply]

include ht in
theorem scalar_coordinate_smooth (η : Primal.Forms A p) (j : A.Index) :
    ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) (toScalarSection c hc η.val))
      (A.chart j).target :=
  (((ScalarPrimalForms.formEquiv E (Fin p)).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
    (η.property j)).congr (fun _ hy ↦ scalar_coordinate c hc A ht η.val j hy)

end ANNS.NativeIdentityFlat
