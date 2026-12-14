module

public import ANNS.ChapterI.BundleConnectionAtlas
public import ANNS.ChapterI.ManifoldExteriorContinuity

/-! # The constructed bundle connection is Fréchet-continuous

Continuous first-jet evaluations describe its graph. The already proved
Fréchet closed graph theorem supplies continuity without an estimate input.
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

namespace ANNS.BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}

local instance instBundleConnectionContinuityModelGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleConnectionContinuityModelComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleConnectionContinuityModelReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleConnectionContinuityFiberGroup :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

def coordinateCLM (j : A.Index) (y : E) :
    Forms A p →L[ℂ] ConnectionForms.Form E ((Fin r → ℂ) →L[ℂ] ℂ) p :=
  (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p)).symm.toContinuousLinearMap.comp
    ((A.formCover (Fin p)).coordinateEvaluation j y)

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem coordinateCLM_apply (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) (f : Forms A p) :
    coordinateCLM A j y f=coordinate A ((A.formCover (Fin p)).glue f) j y := by
  change (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p)).symm
    ((A.formCover (Fin p)).coordinateEvaluation j y f)=_
  rw [(A.formCover (Fin p)).coordinateEvaluation_apply f j hy,coordinate_eq_model A f j hy]

def firstJetCLM (j : A.Index) (y : E) (hy : y ∈ (A.chart j).target) :
    Forms A p →L[ℂ] (E →L[ℝ] ConnectionForms.Form E ((Fin r → ℂ) →L[ℂ] ℂ) p) :=
  (ManifoldExteriorDerivative.postcomposeReal
    (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p)).symm.toContinuousLinearMap).comp
      ((A.formCover (Fin p)).coordinateDerivative j y hy)

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem firstJetCLM_apply (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) (f : Forms A p) :
    firstJetCLM A j y hy f=fderiv ℝ (coordinate A ((A.formCover (Fin p)).glue f) j) y := by
  let q := (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p)).symm
  have heq : coordinate A ((A.formCover (Fin p)).glue f) j =ᶠ[𝓝 y]
      (fun z ↦ q ((A.formCover (Fin p)).coordinateValue f j z)) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy] with z hz
    exact coordinate_eq_model A f j hz
  have hd := (((A.formCover (Fin p)).coordinateValue_smooth f j).differentiableOn (by simp)).differentiableAt
    ((A.chart j).open_target.mem_nhds hy)
  have H := ((q.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun z ↦ q ((A.formCover (Fin p)).coordinateValue f j z)) y=_ at H
  rw [heq.fderiv_eq,H]
  change (q.toContinuousLinearMap.restrictScalars ℝ).comp
    ((A.formCover (Fin p)).coordinateDerivative j y hy f)=_
  rw [(A.formCover (Fin p)).coordinateDerivative_apply]

def operatorCoordinate (Γ : Atlas A) (j : A.Index) (y : E) (hy : y ∈ (A.chart j).target) :
    Forms A p →L[ℂ] ConnectionForms.Form E ((Fin r → ℂ) →L[ℂ] ℂ) (p+1) :=
  (ConnectionForms.jetOperator E ((Fin r → ℂ) →L[ℂ] ℂ) p (Γ.matrix j y)).comp
    ((firstJetCLM A j y hy).prod (coordinateCLM A j y))

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem operatorCoordinate_apply (Γ : Atlas A) (j : A.Index) {y : E}
    (hy : y ∈ (A.chart j).target) (f : Forms A p) :
    operatorCoordinate A Γ j y hy f=localD A Γ ((A.formCover (Fin p)).glue f) j y := by
  change ConnectionForms.jetOperator E _ p (Γ.matrix j y)
    (firstJetCLM A j y hy f,coordinateCLM A j y f)=_
  rw [firstJetCLM_apply A j hy,coordinateCLM_apply A j hy]
  rfl

theorem coordinateCLM_smoothD (Γ : Atlas A) (j : A.Index) {y : E}
    (hy : y ∈ (A.chart j).target) (f : Forms A p) :
    coordinateCLM A j y (smoothD A Γ f)=operatorCoordinate A Γ j y hy f := by
  rw [coordinateCLM_apply A j hy,smoothD_coordinate A Γ f j hy,operatorCoordinate_apply A Γ j hy]

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem forms_ext (f g : Forms A p)
    (h : ∀ j y,y ∈ (A.chart j).target → coordinateCLM A j y f=coordinateCLM A j y g) : f=g := by
  apply Subtype.ext
  funext j i
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ (A.chart j).target
  · have H := (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p)).symm.injective (h j y hy)
    change (A.formCover (Fin p)).coordinateEvaluation j y f=(A.formCover (Fin p)).coordinateEvaluation j y g at H
    rw [(A.formCover (Fin p)).coordinateEvaluation_apply f j hy,
      (A.formCover (Fin p)).coordinateEvaluation_apply g j hy] at H
    exact congrFun H i
  · rw [(f.val j i).property.2 y hy,(g.val j i).property.2 y hy]

def smoothDLM (Γ : Atlas A) : Forms A p →ₗ[ℂ] Forms A (p+1) where
  toFun := smoothD A Γ
  map_add' f g := by
    apply forms_ext A
    intro j y hy
    rw [coordinateCLM_smoothD A Γ j hy,map_add,map_add,
      coordinateCLM_smoothD A Γ j hy,coordinateCLM_smoothD A Γ j hy]
  map_smul' z f := by
    apply forms_ext A
    intro j y hy
    rw [coordinateCLM_smoothD A Γ j hy,map_smul,map_smul,coordinateCLM_smoothD A Γ j hy]
    rfl

def smoothDCLM (Γ : Atlas A) : Forms A p →L[ℂ] Forms A (p+1) where
  toLinearMap := smoothDLM A Γ
  cont := by
    let : IsUniformAddGroup ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_uniformAddGroup
    let : IsUniformAddGroup ((A.formCover (Fin (p+1))).compatible) := (A.formCover (Fin (p+1))).compatible_uniformAddGroup
    let : ContinuousSMul ℝ ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_continuousSMul_real
    let : ContinuousSMul ℝ ((A.formCover (Fin (p+1))).compatible) := (A.formCover (Fin (p+1))).compatible_continuousSMul_real
    let : LocallyConvexSpace ℝ ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_locallyConvex_real
    let : LocallyConvexSpace ℝ ((A.formCover (Fin (p+1))).compatible) := (A.formCover (Fin (p+1))).compatible_locallyConvex_real
    let : CompleteSpace ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_complete
    let : CompleteSpace ((A.formCover (Fin (p+1))).compatible) := (A.formCover (Fin (p+1))).compatible_complete
    let : FirstCountableTopology ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_firstCountable
    let : FirstCountableTopology ((A.formCover (Fin (p+1))).compatible) := (A.formCover (Fin (p+1))).compatible_firstCountable
    apply FrechetClosedGraph.continuous_of_graph_closed ((smoothDLM (p := p) A Γ).restrictScalars ℝ)
    have hc : IsClosed {z : Forms A p × Forms A (p+1) |
        ∀ j (y : (A.chart j).target),coordinateCLM A j y z.2=operatorCoordinate A Γ j y y.property z.1} := by
      simp_rw [ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun y ↦ isClosed_eq
        ((coordinateCLM A j y).continuous.comp continuous_snd)
        ((operatorCoordinate A Γ j y y.property).continuous.comp continuous_fst)
    convert hc using 1
    ext z
    change (z.2=smoothD A Γ z.1) ↔ ∀ j (y : (A.chart j).target),
      coordinateCLM A j y z.2=operatorCoordinate A Γ j y y.property z.1
    constructor
    · intro h j y
      rw [h,coordinateCLM_smoothD A Γ j y.property]
    · intro h
      apply forms_ext A
      intro j y hy
      rw [coordinateCLM_smoothD A Γ j hy]
      exact h j ⟨y,hy⟩

end ANNS.BundleConnection
