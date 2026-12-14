module

public import ANNS.ChapterI.BundleWedgeContinuity
public import ANNS.ChapterI.DistributionExtension

/-! # The continuous LF action and its signed transpose on bundle currents
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p q k : ℕ}

local instance instWedgeLFModelGroup (p : ℕ) :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instWedgeLFModelComplex (p : ℕ) :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instWedgeLFModelReal (p : ℕ) :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instWedgeLFFiberGroup (p : ℕ) :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

local instance instWedgeLFTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance instWedgeLFTangentReal (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)
local instance instWedgeLFTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
variable (a : ManifoldExteriorDerivative.Section (E := E) (M := M) p)
    (ha : ∀ j,ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) a) (A.chart j).target)

def supportedAction (S : Set M) :
    (A.formCover (Fin q)).supported S →L[ℂ] (A.formCover (Fin (p+q))).supported S :=
  ((smoothActionCLM (q := q) A a ha).comp ((A.formCover (Fin q)).supported S).subtypeL).codRestrict
    ((A.formCover (Fin (p+q))).supported S) (fun f ↦ smoothAction_supported A a ha f.val f.property)

variable (K : CompactExhaustion M)

def testActionLM : (A.formCover (Fin q)).TestSpace K →ₗ[ℂ] (A.formCover (Fin (p+q))).TestSpace K where
  toFun f := ⟨smoothAction A a ha f.val,by
    obtain ⟨S,hS,hf⟩ := f.property
    exact ⟨S,hS,smoothAction_supported A a ha f.val hf⟩⟩
  map_add' f g := Subtype.ext ((smoothActionLM A a ha).map_add f.val g.val)
  map_smul' z f := Subtype.ext ((smoothActionLM A a ha).map_smul z f.val)

def testAction : (A.formCover (Fin q)).TestSpace K →L[ℂ] (A.formCover (Fin (p+q))).TestSpace K where
  toLinearMap := testActionLM A a ha K
  cont := by
    apply ((A.formCover (Fin q)).testSpace_continuous_iff K (testActionLM A a ha K)).mpr
    intro n
    have h := ((A.formCover (Fin (p+q))).stageInclusion K n).continuous.comp
      (supportedAction (q := q) A a ha (K n)).continuous
    convert h using 1
    funext f
    apply Subtype.ext
    rfl

theorem testAction_glue (f : (A.formCover (Fin q)).TestSpace K) :
    (A.formCover (Fin (p+q))).glue (testAction A a ha K f).val=
      scalarWedge a ((A.formCover (Fin q)).glue f.val) :=
  glue_smoothAction A a ha f.val

def currentAction (k : ℕ) :
    StrongDual ℂ ((A.formCover (Fin (p+q))).TestSpace K) →L[ℂ]
      StrongDual ℂ ((A.formCover (Fin q)).TestSpace K) :=
  ((-1 : ℂ)^(p*k)) • Distribution.extend (testAction (q := q) A a ha K)

/-- The displayed ANNS formula, with current degree k (test degree q). -/
theorem currentAction_apply (k : ℕ) (T : StrongDual ℂ ((A.formCover (Fin (p+q))).TestSpace K))
    (f : (A.formCover (Fin q)).TestSpace K) :
    currentAction A a ha K k T f=(-1 : ℂ)^(p*k)*T (testAction A a ha K f) := rfl

theorem testAction_changeExhaustion (L : CompactExhaustion M) (f : (A.formCover (Fin q)).TestSpace K) :
    (A.formCover (Fin (p+q))).changeExhaustion K L (testAction A a ha K f)=
      testAction A a ha L ((A.formCover (Fin q)).changeExhaustion K L f) := by
  apply Subtype.ext
  rfl

end ANNS.BundleConnection
