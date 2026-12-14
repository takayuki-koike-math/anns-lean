module

public import ANNS.ChapterI.ManifoldExteriorLocal

/-! # Exterior differentiation takes genuine smooth scalar sections to sections

The conversion to the existing finite-coordinate Fréchet model is constructed
from the actual dual alternating bundle. Smoothness of the output is proved
from its local exterior derivative formula, without a gluing assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {p : ℕ}
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldSmoothExteriorModelGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothExteriorModelComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothExteriorModelReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothExteriorFiberGroup :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

def bundleSection (η : Section (E := E) (M := M) p) (x : M) :
    DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x :=
  (ScalarLineForms.scalarFormEquiv _ _).symm (η x)

theorem bundleSection_coordinate (η : Section (E := E) (M := M) p)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    ((A.formCover (Fin p)).trivialization j).linearMapAt ℂ ((A.chart j).symm y)
      (bundleSection η ((A.chart j).symm y))=
        (scalarCoordinateEquiv (E := E)).symm (coordinate (A.chart j) η y) := by
  apply (scalarCoordinateEquiv (E := E) (p := p)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,A.formCover_coordinate (Fin p) (bundleSection η) j hy]
  change ScalarLineForms.scalarFormEquiv E (Fin p)
    ((DualFormBundle.modelEquiv (E := E) (Fin 1 → ℂ) (Fin p)).symm
      ((DualFormBundle.modelEquiv (E := E) (Fin 1 → ℂ) (Fin p)) _))=_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  ext v
  rw [ScalarLineForms.scalarFormEquiv_apply,SmoothBundle.CoordinateCover.dualFormCoordinate_apply]
  change bundleSection η ((A.chart j).symm y) _
    ((trivializationAt (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)) (A.point j)).symmL ℂ
      ((A.chart j).symm y) (fun _ ↦ 1))=_
  simp only [Trivial.fiberBundle_trivializationAt',Trivial.symmL_trivialization,
    ContinuousLinearMap.id_apply]
  change ScalarLineForms.scalarFormEquiv _ _ ((ScalarLineForms.scalarFormEquiv _ _).symm
    (η ((A.chart j).symm y))) _=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

def smoothBundleSection (η : Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target) :
    ContMDiffSection 𝓘(ℝ,E)
      (Fin (DualFormBundle.rank (E := E) (Fin 1 → ℂ) (Fin p)) → ℂ) ∞
      (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p)) := by
  refine ⟨bundleSection η,?_⟩
  intro x
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  let : MemTrivializationAtlas ((A.formCover (Fin p)).trivialization j) :=
    (A.formCover (Fin p)).trivialization_mem j
  apply (((A.formCover (Fin p)).trivialization j).contMDiffAt_section_iff
    ((A.formCover (Fin p)).source_subset j hj)).mpr
  have hs := ((scalarCoordinateEquiv (E := E) (p := p)).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn (hη j)
  have hc := hs.contMDiffOn.comp
    (contMDiffOn_of_mem_maximalAtlas (A.modelCover.chart_smooth j)) (A.chart j).mapsTo
  apply (hc.contMDiffAt ((A.chart j).open_source.mem_nhds hj)).congr_of_eventuallyEq
  filter_upwards [(A.chart j).open_source.mem_nhds hj] with z hz
  change (((A.formCover (Fin p)).trivialization j) ⟨z,bundleSection η z⟩).2=_
  rw [← congrFun (((A.formCover (Fin p)).trivialization j).coe_linearMapAt_of_mem (R := ℂ)
    ((A.formCover (Fin p)).source_subset j hz)) (bundleSection η z)]
  have H := bundleSection_coordinate A η j ((A.chart j).map_source hz)
  rw [(A.chart j).left_inv hz] at H
  exact H

def ofScalarSection (η : Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target) :
    ManifoldSimplexCurrents.SmoothForms (m := p) A :=
  (A.formCover (Fin p)).sectionFamily (smoothBundleSection A η hη)

theorem scalarForm_ofScalarSection (η : Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target) :
    ManifoldSimplexCurrents.scalarForm A (ofScalarSection A η hη)=η := by
  funext x
  have H := congrArg (fun s ↦ s x)
    ((A.formCover (Fin p)).glue_sectionFamily (smoothBundleSection A η hη))
  change (A.formCover (Fin p)).glue (ofScalarSection A η hη) x=bundleSection η x at H
  unfold ManifoldSimplexCurrents.scalarForm
  rw [H]
  exact (ScalarLineForms.scalarFormEquiv _ _).apply_symm_apply (η x)

theorem scalarForm_injective : Injective (ManifoldSimplexCurrents.scalarForm (m := p) A) := by
  intro f g h
  apply (A.formCover (Fin p)).glue_injective
  funext x
  apply (ScalarLineForms.scalarFormEquiv _ _).injective
  exact congrFun h x

def smoothD (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    ManifoldSimplexCurrents.SmoothForms (m := p+1) A :=
  ofScalarSection A (d A (ManifoldSimplexCurrents.scalarForm A f))
    (d_coordinate_smooth A _ (coordinate_smooth A f))

theorem smoothD_scalarForm (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    ManifoldSimplexCurrents.scalarForm A (smoothD A f)=d A (ManifoldSimplexCurrents.scalarForm A f) :=
  scalarForm_ofScalarSection A _ _

theorem smoothD_coordinate (f : ManifoldSimplexCurrents.SmoothForms (m := p) A)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm A (smoothD A f)) y=
      extDeriv (coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm A f)) y := by
  rw [smoothD_scalarForm]
  exact coordinate_d A _ (coordinate_smooth A f) j hy

theorem smoothD_square (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    smoothD A (smoothD A f)=0 := by
  apply scalarForm_injective A
  rw [smoothD_scalarForm,smoothD_scalarForm,d_square A _ (coordinate_smooth A f)]
  funext x
  change (0 : TangentSpace 𝓘(ℝ,E) x [⋀^Fin (p+2)]→L[ℝ] ℂ)=
    ScalarLineForms.scalarFormEquiv _ _ ((A.formCover (Fin (p+2))).globalEvaluation x 0)
  rw [map_zero,map_zero]

end ANNS.ManifoldExteriorDerivative

