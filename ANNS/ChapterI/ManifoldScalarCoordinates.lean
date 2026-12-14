module

public import ANNS.ChapterI.ManifoldSimplexCurrents
public import ANNS.ChapterI.ExteriorTestDerivative

/-! # Scalar tangent-form coordinates and the exterior derivative overlap rule

These coordinates use the actual inverse-chart tangent map. For the existing
smooth scalar-form space, they are exactly the finite bundle coordinates
followed by a fixed continuous linear equivalence. The exterior derivatives
transform by pullback; no derivative compatibility is an external input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {p : ℕ}

abbrev Section (p : ℕ) := ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ] ℂ

def coordinate (c : OpenPartialHomeomorph M E) (η : Section (E := E) (M := M) p)
    (y : E) : E [⋀^Fin p]→L[ℝ] ℂ :=
  (η (c.symm y)).compContinuousLinearMap (ChartTangentMaps.inverseTangent c y)

theorem coordinate_transition (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (η : Section (E := E) (M := M) p) {y : E} (hy : y ∈ (c.symm.trans d).source) :
    coordinate c η y=(coordinate d η (c.symm.trans d y)).compContinuousLinearMap
      (fderiv ℝ (c.symm.trans d) y) := by
  ext v
  simp only [coordinate,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [ChartTangentMaps.inverseTangent_transition c d hc hd hy]
  have hb : d.symm (d (c.symm y))=c.symm y := d.left_inv (show c.symm y ∈ d.source from hy.2)
  change η (c.symm y) _=η (d.symm (d (c.symm y))) _
  erw [hb]
  rfl

theorem extDeriv_coordinate_transition (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (η : Section (E := E) (M := M) p) {y : E} (hy : y ∈ (c.symm.trans d).source)
    (hη : DifferentiableAt ℝ (coordinate d η) (c.symm.trans d y)) :
    extDeriv (coordinate c η) y=
      (extDeriv (coordinate d η) (c.symm.trans d y)).compContinuousLinearMap
        (fderiv ℝ (c.symm.trans d) y) := by
  have heq : coordinate c η =ᶠ[𝓝 y]
      (fun z ↦ (coordinate d η (c.symm.trans d z)).compContinuousLinearMap
        (fderiv ℝ (c.symm.trans d) z)) := by
    filter_upwards [(c.symm.trans d).open_source.mem_nhds hy] with z hz
    exact coordinate_transition c d hc hd η hz
  rw [heq.extDeriv_eq]
  exact extDeriv_pullback hη
    ((SmoothChartLocalLp.transition_smooth c d hc hd).contDiffAt
      ((c.symm.trans d).open_source.mem_nhds hy)) (by simp)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldScalarCoordinatesModelGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldScalarCoordinatesModelComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldScalarCoordinatesModelReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldScalarCoordinatesFiberGroup :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

def scalarCoordinateEquiv :
    (Fin (DualFormBundle.rank (E := E) (Fin 1 → ℂ) (Fin p)) → ℂ) ≃L[ℂ]
      (E [⋀^Fin p]→L[ℝ] ℂ) :=
  (DualFormBundle.modelEquiv (E := E) (Fin 1 → ℂ) (Fin p)).symm.trans
    (ScalarLineForms.scalarFormEquiv E (Fin p))

theorem coordinate_eq_bundle (f : ManifoldSimplexCurrents.SmoothForms (m := p) A)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm A f) y=
      scalarCoordinateEquiv (E := E) ((A.formCover (Fin p)).coordinateValue f j y) := by
  rw [A.formCover_coordinateValue (Fin p) f j hy]
  change _=ScalarLineForms.scalarFormEquiv E (Fin p)
    ((DualFormBundle.modelEquiv (E := E) (Fin 1 → ℂ) (Fin p)).symm
      ((DualFormBundle.modelEquiv (E := E) (Fin 1 → ℂ) (Fin p)) _))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  ext v
  rw [ScalarLineForms.scalarFormEquiv_apply,SmoothBundle.CoordinateCover.dualFormCoordinate_apply]
  simp only [coordinate,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ManifoldSimplexCurrents.scalarForm,ScalarLineForms.scalarFormEquiv_apply]
  change _=((A.formCover (Fin p)).glue f ((A.chart j).symm y)) _
    ((trivializationAt (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)) (A.point j)).symmL ℂ
      ((A.chart j).symm y) (fun _ ↦ 1))
  simp only [Trivial.fiberBundle_trivializationAt',Trivial.symmL_trivialization,
    ContinuousLinearMap.id_apply]

theorem coordinate_smooth (f : ManifoldSimplexCurrents.SmoothForms (m := p) A)
    (j : A.Index) :
    ContDiffOn ℝ ∞ (coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm A f))
      (A.chart j).target := by
  have h := ((scalarCoordinateEquiv (E := E) (p := p)).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
    ((A.formCover (Fin p)).coordinateValue_smooth f j)
  exact h.congr (fun y hy ↦ coordinate_eq_bundle A f j hy)

theorem smooth_extDeriv_transition (f : ManifoldSimplexCurrents.SmoothForms (m := p) A)
    (j k : A.Index) {y : E} (hy : y ∈ ((A.chart j).symm.trans (A.chart k)).source) :
    extDeriv (coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm A f)) y=
      (extDeriv (coordinate (A.chart k) (ManifoldSimplexCurrents.scalarForm A f))
        ((A.chart j).symm.trans (A.chart k) y)).compContinuousLinearMap
          (fderiv ℝ ((A.chart j).symm.trans (A.chart k)) y) := by
  exact extDeriv_coordinate_transition _ _ (A.modelCover.chart_smooth j)
    (A.modelCover.chart_smooth k) _ hy
    (((coordinate_smooth A f k).differentiableOn (by simp)).differentiableAt
      ((A.chart k).open_target.mem_nhds ((A.chart k).map_source hy.2)))

end ANNS.ManifoldExteriorDerivative
