module

public import ANNS.ChapterI.NativeOpenDifferential
public import ANNS.ChapterI.OpenEuclideanForms
public import ANNS.ChapterI.SmoothFormPullback

/-! # Actual local bundle forms in one adapted chart

An open set contained in a chart is identified with its genuine coordinate
forms. Reconstruction uses the inverse bundle trivialization and the chart
derivative. Smoothness in every other chart follows from the actual smooth
frame and tangent transition laws, without a global extension assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.Primal.Open
open ConnectionForms

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source) {p : ℕ}

local instance : NormedAddCommGroup (Form E (Fin r → ℂ) p) := inferInstance
local instance : NormedSpace ℂ (Form E (Fin r → ℂ) p) := inferInstance
local instance : NormedSpace ℝ (Form E (Fin r → ℂ) p) := inferInstance

def chartToOpen (α : Space A U p) : OpenEuclideanForms.Space (F := Fin r → ℂ) (domain A U j) p :=
  OpenEuclideanForms.pack (domain A U j) (coordinate A α.val j) (α.property.1 j)

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem chartToOpen_apply (α : Space A U p) {y : E} (hy : y ∈ domain A U j) :
    chartToOpen A U j α y=coordinate A α.val j y :=
  OpenEuclideanForms.pack_apply_mem (domain A U j) _ _ hy

include hU in
theorem chartReconstruct_smooth (θ : OpenEuclideanForms.Space (F := Fin r → ℂ) (domain A U j) p) :
    SmoothOn A U (fromCoordinate A j θ) := by
  intro k
  let e := A.coefficientCover.mixedTransition A.coefficientCover k j
  have hsource : (domain A U k : Set E) ⊆ e.source := fun _ hy ↦ ⟨hy.1,hU hy.2⟩
  have hmaps : MapsTo e (domain A U k) (domain A U j) := by
    intro y hy
    refine ⟨(A.chart j).map_source (hU hy.2),?_⟩
    change (A.chart j).symm (e y) ∈ U
    rw [A.coefficientCover.mixedTransition_inverse A.coefficientCover k j (hsource hy)]
    exact hy.2
  have hf := FormPullback.pullback_smooth e θ (domain A U k).isOpen
    ((SmoothChartLocalLp.transition_smooth (A.chart k) (A.chart j)
      (A.modelCover.chart_smooth k) (A.modelCover.chart_smooth j)).mono hsource)
    θ.property.1 hmaps
  have hg := ((coefficientAction E (Fin r → ℂ) p).restrictScalars ℝ).contDiff.comp_contDiffOn
    ((A.coefficientCover.frameChange_smooth A.coefficientCover k j).mono hsource)
  have H := ((ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).contDiff.comp_contDiffOn hg).clm_apply hf
  apply H.congr
  intro y hy
  have ht := A.coefficientCover.formCoordinate_transition A.coefficientCover
    (fromCoordinate A j θ) k j (hsource hy)
  change coordinate A (fromCoordinate A j θ) k y=_ at ht
  rw [ht]
  change coefficientAction E (Fin r → ℂ) p (A.coefficientCover.frameChange A.coefficientCover k j y)
    ((coordinate A (fromCoordinate A j θ) j (e y)).compContinuousLinearMap (fderiv ℝ e y))=_
  rw [coordinate_fromCoordinate A j θ (hmaps hy).1]
  rfl

def chartFromOpen (θ : OpenEuclideanForms.Space (F := Fin r → ℂ) (domain A U j) p) : Space A U p :=
  pack A U (fromCoordinate A j θ) (chartReconstruct_smooth A U j hU θ)

theorem chartFromOpen_coordinate (θ : OpenEuclideanForms.Space (F := Fin r → ℂ) (domain A U j) p)
    {y : E} (hy : y ∈ domain A U j) :
    coordinate A (chartFromOpen A U j hU θ).val j y=θ y := by
  unfold chartFromOpen
  rw [coordinate_congr_at A _ (fromCoordinate A j θ) j y (pack_apply A U _ _ hy.2),
    coordinate_fromCoordinate A j θ hy.1]

theorem chartToOpen_fromOpen (θ : OpenEuclideanForms.Space (F := Fin r → ℂ) (domain A U j) p) :
    chartToOpen A U j (chartFromOpen A U j hU θ)=θ := by
  apply OpenEuclideanForms.ext_of_eqOn (domain A U j)
  intro y hy
  rw [chartToOpen_apply A U j _ hy,chartFromOpen_coordinate A U j hU θ hy]

theorem chartFromOpen_toOpen (α : Space A U p) :
    chartFromOpen A U j hU (chartToOpen A U j α)=α := by
  apply ext A
  intro x hx
  apply coordinate_injective_at A _ _ j (hU hx)
  have hy : A.chart j x ∈ domain A U j :=
    ⟨(A.chart j).map_source (hU hx),by
      change (A.chart j).symm (A.chart j x) ∈ U
      rwa [(A.chart j).left_inv (hU hx)]⟩
  rw [chartFromOpen_coordinate A U j hU _ hy,chartToOpen_apply A U j α hy]

def chartEquiv (p : ℕ) : Space A U p ≃ₗ[ℂ]
    OpenEuclideanForms.Space (F := Fin r → ℂ) (domain A U j) p where
  toFun := chartToOpen A U j
  invFun := chartFromOpen A U j hU
  left_inv := chartFromOpen_toOpen A U j hU
  right_inv := chartToOpen_fromOpen A U j hU
  map_add' α β := by
    apply OpenEuclideanForms.ext_of_eqOn (domain A U j)
    intro y hy
    rw [OpenEuclideanForms.add_apply,chartToOpen_apply A U j _ hy,
      chartToOpen_apply A U j α hy,chartToOpen_apply A U j β hy]
    exact congrFun (map_add (coordinateLM A j) α.val β.val) y
  map_smul' z α := by
    apply OpenEuclideanForms.ext_of_eqOn (domain A U j)
    intro y hy
    rw [OpenEuclideanForms.smul_apply,chartToOpen_apply A U j _ hy,chartToOpen_apply A U j α hy]
    exact congrFun (map_smul (coordinateLM A j) z α.val) y

end ANNS.BundleConnection.Primal.Open
