module

public import ANNS.ChapterI.BundleOpenTestEquiv
public import ANNS.ChapterI.BundleFlatComplex

/-! # The actual flat bundle connection on open-domain LF tests

The already constructed connection preserves each compact support, hence
induces an LF-continuous map on every open. Zero extension commutes with it.
On the whole manifold the existing connection is recovered exactly.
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

namespace ANNS.BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) (Γ : Atlas A)

local instance (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

abbrev OpenTests (U : Opens M) (p : ℕ) := (A.formCover (Fin p)).OpenTestSpace U

local instance (U : Opens M) (p : ℕ) : IsTopologicalAddGroup (OpenTests A U p) := inferInstance
local instance (U : Opens M) (p : ℕ) : ContinuousSMul ℝ (OpenTests A U p) := inferInstance
local instance (U : Opens M) (p : ℕ) : LocallyConvexSpace ℝ (OpenTests A U p) := inferInstance

def openTestDLM (U : Opens M) (p : ℕ) : OpenTests A U p →ₗ[ℂ] OpenTests A U (p+1) where
  toFun f := ⟨smoothD A Γ f.val,by
    obtain ⟨K,hKU,hf⟩ := f.property
    exact ⟨K,hKU,smoothD_supported A Γ K.isCompact.isClosed f.val hf⟩⟩
  map_add' f g := Subtype.ext ((smoothDLM A Γ).map_add f.val g.val)
  map_smul' z f := Subtype.ext ((smoothDLM A Γ).map_smul z f.val)

def openTestD (U : Opens M) (p : ℕ) : OpenTests A U p →L[ℂ] OpenTests A U (p+1) where
  toLinearMap := openTestDLM A Γ U p
  cont := by
    apply ((A.formCover (Fin p)).openTest_continuous_iff U
      (W := OpenTests A U (p+1)) (openTestDLM A Γ U p)).mpr
    intro K
    have h := ((A.formCover (Fin (p+1))).openStageInclusion U K).continuous.comp
      (supportedD (p := p) A Γ K.val K.val.isCompact.isClosed).continuous
    convert h using 1
    funext f
    apply Subtype.ext
    rfl

theorem openTestD_val (U : Opens M) (p : ℕ) (f : OpenTests A U p) :
    (openTestD A Γ U p f).val=smoothD A Γ f.val := rfl

theorem openTestD_inclusion (U V : Opens M) (h : U ≤ V) (p : ℕ) (f : OpenTests A U p) :
    openTestD A Γ V p ((A.formCover (Fin p)).openInclusion U V h f)=
      (A.formCover (Fin (p+1))).openInclusion U V h (openTestD A Γ U p f) := rfl

theorem openTestD_top (K : CompactExhaustion M) (p : ℕ) (f : OpenTests A ⊤ p) :
    (A.formCover (Fin (p+1))).openTopEquiv K (openTestD A Γ ⊤ p f)=
      testDCLM A Γ K ((A.formCover (Fin p)).openTopEquiv K f) := rfl

theorem openTestD_square (hΓ : ParallelFrames A Γ) (U : Opens M) (p : ℕ) (f : OpenTests A U p) :
    openTestD A Γ U (p+1) (openTestD A Γ U p f)=0 :=
  Subtype.ext (smoothD_square_parallel A Γ hΓ f.val)

theorem openTestD_comp (hΓ : ParallelFrames A Γ) (U : Opens M) (p : ℕ) :
    (openTestD A Γ U (p+1)).comp (openTestD A Γ U p)=0 := by
  apply ContinuousLinearMap.ext
  exact openTestD_square A Γ hΓ U p

end ANNS.BundleConnection
