module

public import ANNS.ChapterI.NativeIdentityScalarSections
public import ANNS.ChapterI.NativeOpenFlatComplex
public import ANNS.ChapterI.ScalarOpenChartRegularity

/-! # Actual scalar tangent sections and identity-flat native forms on open subsets -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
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
    (U : Opens M) {p : ℕ}

include ht in
theorem scalar_coordinate_smoothOn (η : Primal.Open.Space A U p) (j : A.Index) :
    ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) (toScalarSection c hc η.val))
      (Primal.Open.domain A U j) :=
  (((ScalarPrimalForms.formEquiv E (Fin p)).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
    (η.property.1 j)).congr (fun _ hy ↦ scalar_coordinate c hc A ht η.val j hy.1)

include ht in
theorem scalar_coordinate_smoothOn_any (η : Primal.Open.Space A U p)
    (a : OpenPartialHomeomorph M E) (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate a (toScalarSection c hc η.val))
      (ManifoldExteriorDerivative.openCoordinateDomain U a) :=
  ManifoldExteriorDerivative.coordinate_smoothOn_of_cover A.chart A.modelCover.chart_smooth
    A.modelCover.covers U _ (scalar_coordinate_smoothOn c hc A ht U η) a ha

def fromScalarOpenSection (η : ManifoldExteriorDerivative.Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) η)
      (Primal.Open.domain A U j)) (hz : ∀ x,x ∉ U → η x=0) : Primal.Open.Space A U p :=
  ⟨fromScalarSection c hc η,⟨fun j ↦
    (((ScalarPrimalForms.formEquiv E (Fin p)).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
      (hη j)).congr (fun _ hy ↦ native_coordinate_fromScalar c hc A ht η j hy.1),by
      intro x hx
      change (ScalarPrimalForms.formEquiv _ _).symm (η x)=0
      rw [hz x hx,map_zero]⟩⟩

theorem toScalar_fromScalarOpenSection
    (η : ManifoldExteriorDerivative.Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) η)
      (Primal.Open.domain A U j)) (hz : ∀ x,x ∉ U → η x=0) :
    toScalarSection c hc (fromScalarOpenSection c hc A ht U η hη hz).val=η :=
  toScalar_fromScalar c hc η

include ht in
theorem toScalar_open_d_coordinate (η : Primal.Open.Space A U p) (j : A.Index) {y : E}
    (hy : y ∈ Primal.Open.domain A U j) :
    ManifoldExteriorDerivative.coordinate (A.chart j)
      (toScalarSection c hc (NativeOpenFlat.d c hc A U p η).val) y=
        extDeriv (ManifoldExteriorDerivative.coordinate (A.chart j) (toScalarSection c hc η.val)) y := by
  rw [scalar_coordinate c hc A ht _ j hy.1]
  change ScalarPrimalForms.formEquiv E (Fin (p+1))
    (Primal.coordinate A (Primal.Open.d A (c.nativePrimalConnection hc A) U p η).val j y)=_
  rw [Primal.Open.d_coordinate A (c.nativePrimalConnection hc A) U η j hy,c.nativePrimal_localD]
  have he : ManifoldExteriorDerivative.coordinate (A.chart j) (toScalarSection c hc η.val) =ᶠ[𝓝 y]
      (fun z ↦ ScalarPrimalForms.formEquiv E (Fin p) (Primal.coordinate A η.val j z)) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy.1] with z hz
    exact scalar_coordinate c hc A ht η.val j hz
  rw [he.extDeriv_eq,ScalarPrimalForms.extDeriv_formEquiv _
    (((η.property.1 j).contDiffAt ((Primal.Open.domain A U j).isOpen.mem_nhds hy)).differentiableAt (by simp))]

end ANNS.NativeIdentityFlat
