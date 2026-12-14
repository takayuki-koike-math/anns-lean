module

public import ANNS.ChapterI.NativeOpenChartTests

/-! # Reconstructing compact tests from an actual bundle chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.OpenChart
open ConnectionForms
open scoped Distributions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source) {p : ℕ}

local instance reconstructionModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance reconstructionModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance reconstructionModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance reconstructionFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

include hU in
theorem reconstruct_smoothOn (θ : OpenEuclideanForms.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p) :
    ∀ k,ContDiffOn ℝ ∞ (coordinate A (fromCoordinate A j θ) k) (domain A U k) := by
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
  have hg := ((coefficientAction E ((Fin r → ℂ) →L[ℂ] ℂ) p).restrictScalars ℝ).contDiff.comp_contDiffOn
    ((A.coefficientCover.dualFrameChange_smooth A.coefficientCover k j).mono hsource)
  have H := ((ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).contDiff.comp_contDiffOn hg).clm_apply hf
  apply H.congr
  intro y hy
  have ht := A.coefficientCover.dualFormCoordinate_transition A.coefficientCover
    (fromCoordinate A j θ) k j (hsource hy)
  change coordinate A (fromCoordinate A j θ) k y=_ at ht
  rw [ht]
  change coefficientAction E ((Fin r → ℂ) →L[ℂ] ℂ) p (A.coefficientCover.dualFrameChange A.coefficientCover k j y)
    ((coordinate A (fromCoordinate A j θ) j (e y)).compContinuousLinearMap (fderiv ℝ e y))=_
  rw [coordinate_fromCoordinate A j θ (hmaps hy).1]
  rfl

def testToOpen (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p) :
    OpenEuclideanForms.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p :=
  ⟨θ,θ.contDiff.contDiffOn,fun _ hx ↦ θ.zero_on_compl hx⟩

def inverseCompact (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p) : Compacts M :=
  ⟨(A.chart j).symm '' tsupport θ,θ.hasCompactSupport.image_of_continuousOn
    ((A.chart j).continuousOn_symm.mono (fun _ hy ↦ (θ.tsupport_subset hy).1))⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
  [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem inverseCompact_subset (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p) :
    (inverseCompact A U j θ : Set M) ⊆ U := by
  rintro x ⟨y,hy,rfl⟩
  exact (θ.tsupport_subset hy).2

def reconstructSection (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p) :
    Section (E := E) (B := B) p := by
  classical
  exact fun x ↦ if x ∈ U then fromCoordinate A j θ x else 0

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem reconstructSection_apply (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p)
    {x : M} (hx : x ∈ U) : reconstructSection A U j θ x=fromCoordinate A j θ x := by
  classical
  exact ite_eq_left hx

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem reconstructSection_zero (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p)
    {x : M} (hx : x ∉ U) : reconstructSection A U j θ x=0 := by
  classical
  exact ite_eq_right hx

include hU in
omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem reconstructSection_supported
    (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p)
    {x : M} (hx : x ∉ inverseCompact A U j θ) : reconstructSection A U j θ x=0 := by
  by_cases hxU : x ∈ U
  · rw [reconstructSection_apply A U j θ hxU]
    have hn : A.chart j x ∉ tsupport θ := fun h ↦ hx ⟨A.chart j x,h,(A.chart j).left_inv (hU hxU)⟩
    unfold fromCoordinate
    rw [image_eq_zero_of_notMem_tsupport hn,map_zero,map_zero]
  · exact reconstructSection_zero A U j θ hxU

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem dualCoordinate_congr (α β : Section (E := E) (B := B) p) (k : A.Index) (y : E)
    (h : α ((A.chart k).symm y)=β ((A.chart k).symm y)) : coordinate A α k y=coordinate A β k y := by
  unfold coordinate SmoothBundle.CoordinateCover.dualFormCoordinate
  rw [h]

variable [T2Space M]

include hU in
theorem reconstructSection_smooth
    (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p) (k : A.Index) :
    ContDiffOn ℝ ∞ (coordinate A (reconstructSection A U j θ) k) (A.chart k).target := by
  intro y hy
  by_cases hxU : (A.chart k).symm y ∈ U
  · have hs := reconstruct_smoothOn A U j hU (testToOpen A U j θ) k
    have he : coordinate A (reconstructSection A U j θ) k=ᶠ[𝓝 y]
        coordinate A (fromCoordinate A j θ) k := by
      filter_upwards [(domain A U k).isOpen.mem_nhds ⟨hy,hxU⟩] with z hz
      exact dualCoordinate_congr A _ _ k z (reconstructSection_apply A U j θ hz.2)
    exact ((hs.contDiffAt ((domain A U k).isOpen.mem_nhds ⟨hy,hxU⟩)).congr_of_eventuallyEq he).contDiffWithinAt
  · have hn : (A.chart k).symm y ∉ inverseCompact A U j θ :=
      fun h ↦ hxU (inverseCompact_subset A U j θ h)
    have he : coordinate A (reconstructSection A U j θ) k=ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [((A.chart k).continuousAt_symm hy).eventually
        ((inverseCompact A U j θ).isCompact.isClosed.isOpen_compl.mem_nhds hn)] with z hz
      unfold coordinate SmoothBundle.CoordinateCover.dualFormCoordinate
      rw [reconstructSection_supported A U j hU θ hz]
      rfl
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

def fromTest (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p) : OpenTests A U p :=
  ⟨ofSection A (reconstructSection A U j θ) (reconstructSection_smooth A U j hU θ),
    inverseCompact A U j θ,inverseCompact_subset A U j θ,by
      intro x hx
      change (A.formCover (Fin p)).glue (ofSection A _ _) x=0
      rw [glue_ofSection]
      exact reconstructSection_supported A U j hU θ hx⟩

theorem fromTest_glue (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p) :
    (A.formCover (Fin p)).glue (fromTest A U j hU θ).val=reconstructSection A U j θ :=
  glue_ofSection A _ _

theorem toTest_fromTest (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p) :
    toTest A U j hU (fromTest A U j hU θ)=θ := by
  apply TestFunction.ext
  intro y
  by_cases hy : y ∈ domain A U j
  · change toOpen A U j (fromTest A U j hU θ).val y=θ y
    rw [toOpen_apply A U j _ hy,fromTest_glue A U j hU θ,
      dualCoordinate_congr A _ (fromCoordinate A j θ) j y (reconstructSection_apply A U j θ hy.2),
      coordinate_fromCoordinate A j θ hy.1]
  · rw [(toTest A U j hU (fromTest A U j hU θ)).zero_on_compl hy,θ.zero_on_compl hy]

theorem fromTest_toTest (f : OpenTests A U p) : fromTest A U j hU (toTest A U j hU f)=f := by
  apply (A.formCover (Fin p)).openTest_ext U
  intro x
  rw [fromTest_glue]
  by_cases hx : x ∈ U
  · rw [reconstructSection_apply A U j _ hx]
    apply coordinate_injective_at A _ _ j (hU hx)
    have hy : A.chart j x ∈ domain A U j :=
      ⟨(A.chart j).map_source (hU hx),by
        change (A.chart j).symm (A.chart j x) ∈ U
        rwa [(A.chart j).left_inv (hU hx)]⟩
    rw [coordinate_fromCoordinate A j _ hy.1]
    exact toOpen_apply A U j f.val hy
  · rw [reconstructSection_zero A U j _ hx,(A.formCover (Fin p)).openTest_zero_outside U f hx]

def testEquiv : OpenTests A U p ≃ₗ[ℂ]
    CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p :=
  { toTestLM A U j hU with
    invFun := fromTest A U j hU
    left_inv := fromTest_toTest A U j hU
    right_inv := toTest_fromTest A U j hU }

end ANNS.BundleConnection.OpenChart
