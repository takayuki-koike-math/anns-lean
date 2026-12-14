module

public import ANNS.ChapterI.BundleOpenWeighted

/-! # LF continuity of relative multiplication on native bundle tests

Each compact support is sent to its intersection with the closed support
of the weight. The actual fixed-support map has a closed graph, detected
by point evaluations. The proved LF universal property then gives continuity.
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

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B) [T2Space M]
    (W : Opens M) (a : M → ℂ) (ha : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ a W)
    (U : Opens M) (hzero : ∀ x ∈ W,x ∉ U → a=ᶠ[𝓝 x] 0)

def openWeightedStageLM (K : OpenSupport W) :
    C.supported K.val →ₗ[ℂ] C.supported (weightedSupport W a U hzero K).val :=
  (((C.openCompactSections U).subtype.comp (C.openWeightedLM W a ha U hzero)).comp
    (C.openStageInclusion W K).toLinearMap).codRestrict _
      (fun f ↦ C.openWeightedSmooth_supported W a ha (C.openStageInclusion W K f) K.val f.property)

theorem openWeightedStage_glue (K : OpenSupport W) (f : C.supported K.val) (x : M) :
    C.glue (C.openWeightedStageLM W a ha U hzero K f).val x=a x • C.glue f.val x :=
  C.openWeighted_glue W a ha U hzero (C.openStageInclusion W K f) x

theorem openWeightedStage_continuous (K : OpenSupport W) :
    Continuous (C.openWeightedStageLM W a ha U hzero K) := by
  let L := (weightedSupport W a U hzero K).val
  apply FrechetClosedGraph.continuous_of_graph_closed
    ((C.openWeightedStageLM W a ha U hzero K).restrictScalars ℝ)
  have hclosed : IsClosed {z : C.supported K.val × C.supported L |
      ∀ x,C.glue z.2.val x=a x • C.glue z.1.val x} := by
    simp_rw [ofPred_forall]
    refine isClosed_iInter fun x ↦ ?_
    let : T2Space (B x) := FiberBundle.t2Space (Fin r → ℂ) B x
    let e := VectorBundle.continuousLinearEquivAt ℂ (Fin r → ℂ) B x
    have hm : Continuous (fun b : B x ↦ a x • b) :=
      (e.symm.continuous.comp (e.continuous.const_smul (a x))).congr (fun b ↦ by
        change e.symm (a x • e b)=a x • b
        rw [map_smul,e.symm_apply_apply])
    exact isClosed_eq ((C.globalEvaluation x).continuous.comp (continuous_subtypeVal.comp continuous_snd))
      (hm.comp ((C.globalEvaluation x).continuous.comp (continuous_subtypeVal.comp continuous_fst)))
  convert hclosed using 1
  ext z
  change z.2=C.openWeightedStageLM W a ha U hzero K z.1 ↔
    ∀ x,C.glue z.2.val x=a x • C.glue z.1.val x
  constructor
  · intro h x
    rw [h,C.openWeightedStage_glue]
  · intro h
    apply Subtype.ext
    apply C.glue_injective
    funext x
    exact (h x).trans (C.openWeightedStage_glue W a ha U hzero K z.1 x).symm

def openWeightedStage (K : OpenSupport W) :
    C.supported K.val →L[ℂ] C.supported (weightedSupport W a U hzero K).val :=
  ⟨C.openWeightedStageLM W a ha U hzero K,C.openWeightedStage_continuous W a ha U hzero K⟩

def openWeightedCLM : C.OpenTestSpace W →L[ℂ] C.OpenTestSpace U where
  toLinearMap := C.openWeightedLM W a ha U hzero
  cont := by
    apply (C.openTest_continuous_iff W (C.openWeightedLM W a ha U hzero)).mpr
    intro K
    exact (C.openStageInclusion U (weightedSupport W a U hzero K)).continuous.comp
      (C.openWeightedStage W a ha U hzero K).continuous

theorem openWeightedCLM_glue (f : C.OpenTestSpace W) (x : M) :
    C.glue (C.openWeightedCLM W a ha U hzero f).val x=a x • C.glue f.val x :=
  C.openWeighted_glue W a ha U hzero f x

end ANNS.SmoothBundle.CoordinateCover
