module

public import ANNS.ChapterI.ManifoldSmoothExterior
public import ANNS.ChapterI.BundleCoordinateDerivative

/-! # The global scalar exterior derivative is a continuous complex linear map

The graph is closed because each output coordinate is the alternation of a
continuous first-jet evaluation. Both section spaces are the actual Fréchet
spaces already constructed. No continuity or estimate is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.ManifoldExteriorDerivative

section Postcomposition
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

def postcomposeReal (L : F →L[ℂ] G) : (E →L[ℝ] F) →L[ℂ] (E →L[ℝ] G) where
  toFun T := L.restrictScalars ℝ ∘L T
  map_add' S T := by ext v; exact L.map_add (S v) (T v)
  map_smul' z T := by ext v; exact L.map_smul z (T v)
  cont := ((L.restrictScalars ℝ).postcomp E).continuous

end Postcomposition

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {p : ℕ}
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldExteriorContinuityModelGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldExteriorContinuityModelComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldExteriorContinuityModelReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldExteriorContinuityFiberGroup :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

def coordinateCLM (j : A.Index) (y : E) :
    ManifoldSimplexCurrents.SmoothForms (m := p) A →L[ℂ] (E [⋀^Fin p]→L[ℝ] ℂ) :=
  (scalarCoordinateEquiv (E := E)).toContinuousLinearMap.comp
    ((A.formCover (Fin p)).coordinateEvaluation j y)

theorem coordinateCLM_apply (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target)
    (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    coordinateCLM A j y f=coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm A f) y := by
  change scalarCoordinateEquiv (E := E) ((A.formCover (Fin p)).coordinateEvaluation j y f)=_
  rw [(A.formCover (Fin p)).coordinateEvaluation_apply f j hy,coordinate_eq_bundle A f j hy]

def derivativeCoordinateCLM (j : A.Index) (y : E) (hy : y ∈ (A.chart j).target) :
    ManifoldSimplexCurrents.SmoothForms (m := p) A →L[ℂ] (E [⋀^Fin (p+1)]→L[ℝ] ℂ) :=
  (ExteriorDerivative.alternation E ℂ p).comp
    ((postcomposeReal (scalarCoordinateEquiv (E := E)).toContinuousLinearMap).comp
      ((A.formCover (Fin p)).coordinateDerivative j y hy))

theorem derivativeCoordinateCLM_apply (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target)
    (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    derivativeCoordinateCLM A j y hy f=
      extDeriv (coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm A f)) y := by
  have heq : coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm A f) =ᶠ[𝓝 y]
      (fun z ↦ scalarCoordinateEquiv (E := E) ((A.formCover (Fin p)).coordinateValue f j z)) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy] with z hz
    exact coordinate_eq_bundle A f j hz
  have hd := (((A.formCover (Fin p)).coordinateValue_smooth f j).differentiableOn (by simp)).differentiableAt
    ((A.chart j).open_target.mem_nhds hy)
  have H := (((scalarCoordinateEquiv (E := E) (p := p)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun z ↦ scalarCoordinateEquiv (E := E)
    ((A.formCover (Fin p)).coordinateValue f j z)) y=_ at H
  rw [extDeriv,heq.fderiv_eq,H]
  change ExteriorDerivative.alternation E ℂ p
    (((scalarCoordinateEquiv (E := E)).toContinuousLinearMap.restrictScalars ℝ).comp
      ((A.formCover (Fin p)).coordinateDerivative j y hy f))=_
  rw [(A.formCover (Fin p)).coordinateDerivative_apply]
  rfl

theorem coordinateCLM_smoothD (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target)
    (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    coordinateCLM A j y (smoothD A f)=derivativeCoordinateCLM A j y hy f := by
  rw [coordinateCLM_apply A j hy,smoothD_coordinate A f j hy,derivativeCoordinateCLM_apply A j hy]

theorem forms_ext (f g : ManifoldSimplexCurrents.SmoothForms (m := p) A)
    (h : ∀ j y,y ∈ (A.chart j).target → coordinateCLM A j y f=coordinateCLM A j y g) : f=g := by
  apply Subtype.ext
  funext j i
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ (A.chart j).target
  · have H := (scalarCoordinateEquiv (E := E) (p := p)).injective (h j y hy)
    change (A.formCover (Fin p)).coordinateEvaluation j y f=
      (A.formCover (Fin p)).coordinateEvaluation j y g at H
    rw [(A.formCover (Fin p)).coordinateEvaluation_apply f j hy,
      (A.formCover (Fin p)).coordinateEvaluation_apply g j hy] at H
    exact congrFun H i
  · rw [(f.val j i).property.2 y hy,(g.val j i).property.2 y hy]

def smoothDLM : ManifoldSimplexCurrents.SmoothForms (m := p) A →ₗ[ℂ]
    ManifoldSimplexCurrents.SmoothForms (m := p+1) A where
  toFun := smoothD A
  map_add' f g := by
    apply forms_ext A
    intro j y hy
    rw [coordinateCLM_smoothD A j hy,map_add,map_add,
      coordinateCLM_smoothD A j hy,coordinateCLM_smoothD A j hy]
  map_smul' z f := by
    apply forms_ext A
    intro j y hy
    rw [coordinateCLM_smoothD A j hy,map_smul,map_smul,coordinateCLM_smoothD A j hy]
    rfl

def smoothDCLM : ManifoldSimplexCurrents.SmoothForms (m := p) A →L[ℂ]
    ManifoldSimplexCurrents.SmoothForms (m := p+1) A where
  toLinearMap := smoothDLM A
  cont := by
    let : IsUniformAddGroup ((A.formCover (Fin p)).compatible) :=
      (A.formCover (Fin p)).compatible_uniformAddGroup
    let : IsUniformAddGroup ((A.formCover (Fin (p+1))).compatible) :=
      (A.formCover (Fin (p+1))).compatible_uniformAddGroup
    let : ContinuousSMul ℝ ((A.formCover (Fin p)).compatible) :=
      (A.formCover (Fin p)).compatible_continuousSMul_real
    let : ContinuousSMul ℝ ((A.formCover (Fin (p+1))).compatible) :=
      (A.formCover (Fin (p+1))).compatible_continuousSMul_real
    let : LocallyConvexSpace ℝ ((A.formCover (Fin p)).compatible) :=
      (A.formCover (Fin p)).compatible_locallyConvex_real
    let : LocallyConvexSpace ℝ ((A.formCover (Fin (p+1))).compatible) :=
      (A.formCover (Fin (p+1))).compatible_locallyConvex_real
    let : CompleteSpace ((A.formCover (Fin p)).compatible) :=
      (A.formCover (Fin p)).compatible_complete
    let : CompleteSpace ((A.formCover (Fin (p+1))).compatible) :=
      (A.formCover (Fin (p+1))).compatible_complete
    let : FirstCountableTopology ((A.formCover (Fin p)).compatible) :=
      (A.formCover (Fin p)).compatible_firstCountable
    let : FirstCountableTopology ((A.formCover (Fin (p+1))).compatible) :=
      (A.formCover (Fin (p+1))).compatible_firstCountable
    apply FrechetClosedGraph.continuous_of_graph_closed ((smoothDLM (p := p) A).restrictScalars ℝ)
    have hc : IsClosed {z : ManifoldSimplexCurrents.SmoothForms (m := p) A ×
        ManifoldSimplexCurrents.SmoothForms (m := p+1) A |
        ∀ j (y : (A.chart j).target),coordinateCLM A j y z.2=derivativeCoordinateCLM A j y y.property z.1} := by
      simp_rw [ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun y ↦ isClosed_eq
        ((coordinateCLM A j y).continuous.comp continuous_snd)
        ((derivativeCoordinateCLM A j y y.property).continuous.comp continuous_fst)
    convert hc using 1
    ext z
    change (z.2=smoothD A z.1) ↔ ∀ j (y : (A.chart j).target),
      coordinateCLM A j y z.2=derivativeCoordinateCLM A j y y.property z.1
    constructor
    · intro h j y
      rw [h,coordinateCLM_smoothD A j y.property]
    · intro h
      apply forms_ext A
      intro j y hy
      rw [coordinateCLM_smoothD A j hy]
      exact h j ⟨y,hy⟩

theorem smoothDCLM_square : (smoothDCLM (p := p+1) A).comp (smoothDCLM (p := p) A)=0 := by
  apply ContinuousLinearMap.ext
  intro f
  exact smoothD_square A f

end ANNS.ManifoldExteriorDerivative
