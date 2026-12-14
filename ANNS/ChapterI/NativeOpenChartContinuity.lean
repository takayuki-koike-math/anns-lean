module

public import ANNS.ChapterI.NativeOpenChartReconstruction

/-! # Actual LF topology in the native local chart comparison

Both directions are continuous on each fixed compact support by point
evaluation and the proved Frechet closed graph theorem. The actual LF
universal properties then give a continuous linear equivalence.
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

namespace ANNS.BundleConnection.OpenChart
open ConnectionForms
open scoped Distributions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source) {p : ℕ}

local instance continuityModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance continuityModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance continuityModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance continuityFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance


def toSupportedLM (S : Compacts M) (hS : (S : Set M) ⊆ U) : (A.formCover (Fin p)).supported S →ₗ[ℂ]
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) (imageCompact A U j hU S hS) where
  toFun f := ⟨toOpen A U j f.val,toOpen_smooth A U j hU f.val S hS f.property,
    fun _ hy ↦ toOpen_zero_outside A U j f.val S f.property hy⟩
  map_add' f g := ContDiffMapSupportedIn.ext (fun y ↦ congrArg (fun θ ↦ θ y)
    ((toTestLM A U j hU).map_add
      ((A.formCover (Fin p)).openStageInclusion U ⟨S,hS⟩ f)
      ((A.formCover (Fin p)).openStageInclusion U ⟨S,hS⟩ g)))
  map_smul' z f := ContDiffMapSupportedIn.ext (fun y ↦ congrArg (fun θ ↦ θ y)
    ((toTestLM A U j hU).map_smul z ((A.formCover (Fin p)).openStageInclusion U ⟨S,hS⟩ f)))

theorem toSupported_continuous (S : Compacts M) (hS : (S : Set M) ⊆ U) :
    Continuous (toSupportedLM (p := p) A U j hU S hS) := by
  let : IsUniformAddGroup ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_uniformAddGroup S
  let : ContinuousSMul ℝ ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_continuousSMul_real S
  let : LocallyConvexSpace ℝ ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_locallyConvex_real S
  let : CompleteSpace ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_complete S
  let : FirstCountableTopology ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_firstCountable S
  refine SmoothVectorSupported.continuous_fromFrechet (X := (A.formCover (Fin p)).supported S)
    (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ))
    (imageCompact A U j hU S hS) (toSupportedLM A U j hU S hS) ?_
  intro y
  by_cases hy : y ∈ domain A U j
  · exact ((coordinateCLM A j y).continuous.comp continuous_subtypeVal).congr (fun f ↦ by
      change coordinateCLM A j y f.val=toOpen A U j f.val y
      rw [coordinateCLM_apply A j hy.1,toOpen_apply A U j f.val hy])
  · exact continuous_const.congr (fun f ↦
      (OpenEuclideanForms.apply_notMem (domain A U j) (toOpen A U j f.val) hy).symm)

def toSupportedCLM (S : Compacts M) (hS : (S : Set M) ⊆ U) : (A.formCover (Fin p)).supported S →L[ℂ]
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) (imageCompact A U j hU S hS) :=
  ⟨toSupportedLM A U j hU S hS,toSupported_continuous A U j hU S hS⟩

theorem toTest_continuous : Continuous (toTestLM (p := p) A U j hU) := by
  apply ((A.formCover (Fin p)).openTest_continuous_iff U (toTestLM A U j hU)).mpr
  intro S
  exact ((TestFunction.ofSupportedInCLM ℂ (imageCompact_subset A U j hU S.val S.property)).continuous.comp
    (toSupportedCLM (p := p) A U j hU S.val S.property).continuous).congr (fun f ↦ by
      apply TestFunction.ext
      intro y
      rfl)

variable [T2Space M] [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

def fromSupportedLM (S : Compacts E) (hS : (S : Set E) ⊆ domain A U j) :
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S →ₗ[ℂ]
      (A.formCover (Fin p)).supported ((A.chart j).symm '' (S : Set E)) :=
  (((A.formCover (Fin p)).openTestForget U).toLinearMap.comp
    ((testEquiv A U j hU).symm.toLinearMap.comp
      (TestFunction.ofSupportedInCLM ℂ hS).toLinearMap)).codRestrict _ (by
    intro θ x hx
    change (A.formCover (Fin p)).glue (fromTest A U j hU (TestFunction.ofSupportedIn hS θ)).val x=0
    rw [fromTest_glue]
    exact reconstructSection_supported A U j hU (TestFunction.ofSupportedIn hS θ)
      (fun h ↦ hx (image_mono θ.tsupport_subset h)))

theorem fromSupported_continuous (S : Compacts E) (hS : (S : Set E) ⊆ domain A U j) :
    Continuous (fromSupportedLM (p := p) A U j hU S hS) := by
  let : CompleteSpace (SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S) :=
    SmoothVectorSupported.completeSpace S
  let : FirstCountableTopology (SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S) :=
    SmoothVectorSupported.firstCountable S
  apply BundleConnection.supported_continuous_fromFrechet
    (X := SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S)
    A _ (fromSupportedLM A U j hU S hS)
  intro x v z
  by_cases hx : x ∈ U
  · let L := (SmoothBundle.AdaptedCenters.formFiberEvaluation x v z).comp
      ((((A.formCover (Fin p)).trivialization j).symmL ℂ x).comp
        (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p)).toContinuousLinearMap)
    exact (L.continuous.comp (continuous_eval_const (A.chart j x))).congr (fun θ ↦ by
      change L (θ (A.chart j x))=
        ((A.formCover (Fin p)).glue (fromTest A U j hU (TestFunction.ofSupportedIn hS θ)).val x) v z
      rw [fromTest_glue,reconstructSection_apply A U j _ hx]
      rfl)
  · exact continuous_const.congr (fun θ ↦ by
      change 0=((A.formCover (Fin p)).glue (fromTest A U j hU (TestFunction.ofSupportedIn hS θ)).val x) v z
      rw [fromTest_glue,reconstructSection_zero A U j _ hx]
      rfl)

def fromSupportedCLM (S : Compacts E) (hS : (S : Set E) ⊆ domain A U j) :
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S →L[ℂ]
      (A.formCover (Fin p)).supported ((A.chart j).symm '' (S : Set E)) :=
  ⟨fromSupportedLM A U j hU S hS,fromSupported_continuous A U j hU S hS⟩

theorem fromTest_continuous : Continuous ((testEquiv (p := p) A U j hU).symm) := by
  apply (TestFunction.continuous_iff_continuous_comp (testEquiv (p := p) A U j hU).symm.toLinearMap).mpr
  intro S hS
  let T : Compacts M := ⟨(A.chart j).symm '' (S : Set E),S.isCompact.image_of_continuousOn
    ((A.chart j).continuousOn_symm.mono (fun _ hy ↦ (hS hy).1))⟩
  have hTU : (T : Set M) ⊆ U := by
    rintro x ⟨y,hy,rfl⟩
    exact (hS hy).2
  exact (((A.formCover (Fin p)).openStageInclusion U ⟨T,hTU⟩).continuous.comp
    (fromSupportedCLM (p := p) A U j hU S hS).continuous).congr (fun θ ↦ by
      apply Subtype.ext
      rfl)

def testContinuousEquiv : OpenTests A U p ≃L[ℂ]
    CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p where
  toLinearEquiv := testEquiv A U j hU
  continuous_toFun := toTest_continuous A U j hU
  continuous_invFun := fromTest_continuous A U j hU

end ANNS.BundleConnection.OpenChart
