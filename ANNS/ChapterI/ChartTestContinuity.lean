module

public import ANNS.ChapterI.ChartCompactForms
public import ANNS.ChapterI.FrechetEvaluationCriteria

/-! # The forward full-chart identification is LF-continuous

On every native compact-support stage, the coordinate form lies in the
fixed Euclidean support c(K). Evaluation and the closed graph theorem prove
continuity on that stage, then the actual LF universal property applies.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace Bundle
open scoped ContDiff Manifold Distributions

namespace ANNS.ChartCompactForms
open ManifoldExteriorDerivative ManifoldSimplexCurrents ChartScalarReconstruction ManifoldFormMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hs : c.source=univ) {p : ℕ}

local instance instChartTestContinuity1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instChartTestContinuity2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instChartTestContinuity3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instChartTestContinuity4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance

def chartImageCompact (S : Compacts M) : Compacts E :=
  ⟨c '' (S : Set M),S.isCompact.image (globalChart_continuous c hs)⟩

def toSupportedLM (S : Compacts M) : (A.formCover (Fin p)).supported S →ₗ[ℂ]
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ℂ) (chartImageCompact c hs S) where
  toFun f := ⟨toOpenForm c hc A f.val,coordinates_contDiff A c hc hs f.val S.isCompact f.property,
    fun _ hy ↦ coordinates_zero_outside_image A c hc f.val f.property hy⟩
  map_add' f g := by
    apply ContDiffMapSupportedIn.ext
    intro y
    exact congrArg (fun η : OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p ↦ η y)
      ((ChartOpenForms.toOpenLM A c hc).map_add f.val g.val)
  map_smul' z f := by
    apply ContDiffMapSupportedIn.ext
    intro y
    exact congrArg (fun η : OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p ↦ η y)
      ((ChartOpenForms.toOpenLM A c hc).map_smul z f.val)

omit [T2Space M] in
theorem toSupported_continuous (S : Compacts M) : Continuous (toSupportedLM (p := p) A c hc hs S) := by
  let : IsUniformAddGroup ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_uniformAddGroup S
  let : ContinuousSMul ℝ ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_continuousSMul_real S
  let : LocallyConvexSpace ℝ ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_locallyConvex_real S
  let : CompleteSpace ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_complete S
  let : FirstCountableTopology ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_firstCountable S
  refine SmoothVectorSupported.continuous_fromFrechet (X := (A.formCover (Fin p)).supported S)
    (chartImageCompact c hs S) (toSupportedLM A c hc hs S) ?_
  intro y
  by_cases hy : y ∈ c.target
  · have hev : Continuous (fun f : (A.formCover (Fin p)).supported S ↦
        coordinate c (scalarForm A f.val) y) :=
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (ChartTangentMaps.inverseTangent c y)).continuous.comp
        ((scalarValueCLM A (c.symm y)).continuous.comp continuous_subtypeVal)
    exact hev.congr (fun f ↦ (toOpenForm_apply c hc A f.val hy).symm)
  · apply continuous_const.congr
    intro f
    exact (OpenEuclideanForms.apply_notMem (targetOpen c) (toOpenForm c hc A f.val) hy).symm

def toSupportedCLM (S : Compacts M) : (A.formCover (Fin p)).supported S →L[ℂ]
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ℂ) (chartImageCompact c hs S) :=
  ⟨toSupportedLM A c hc hs S,toSupported_continuous A c hc hs S⟩

omit [T2Space M] in
theorem toTest_continuous (K : CompactExhaustion M) : Continuous (toTestLM (p := p) A c hc hs K) := by
  apply ((A.formCover (Fin p)).testSpace_continuous_iff K (toTestLM A c hc hs K)).mpr
  intro n
  let S : Compacts M := ⟨K n,K.isCompact n⟩
  have hsub : (chartImageCompact c hs S : Set E) ⊆ targetOpen c := by
    rintro y ⟨x,_,rfl⟩
    exact c.map_source (hs ▸ mem_univ x)
  exact ((TestFunction.ofSupportedInCLM ℂ hsub).continuous.comp
    (toSupportedCLM (p := p) A c hc hs S).continuous).congr (fun f ↦ by
      apply TestFunction.ext
      intro y
      rfl)

def toTestCLM (K : CompactExhaustion M) : ManifoldCompactDeRham.Space A K p →L[ℂ]
    CompactDeRham.Space (F := ℂ) (targetOpen c) p :=
  ⟨toTestLM A c hc hs K,toTest_continuous A c hc hs K⟩

end ANNS.ChartCompactForms
