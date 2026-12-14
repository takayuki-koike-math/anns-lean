module

public import ANNS.ChapterI.BundleWedgeSections

/-! # Continuity on the Fréchet space of genuine dual-bundle forms

Coordinate evaluations identify the graph with an intersection of closed
sets. The bilinear operation was proved smooth in each trivialization.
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

local instance instWedgeCModelGroup (p : ℕ) :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instWedgeCModelComplex (p : ℕ) :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instWedgeCModelReal (p : ℕ) :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instWedgeCFiberGroup (p : ℕ) :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

local instance instWedgeCTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance instWedgeCTangentReal (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)
local instance instWedgeCTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
variable (a : ManifoldExteriorDerivative.Section (E := E) (M := M) p)
    (ha : ∀ j,ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) a) (A.chart j).target)

def smoothActionLM : Forms A q →ₗ[ℂ] Forms A (p+q) where
  toFun := smoothAction A a ha
  map_add' f g := by
    apply forms_ext A
    intro j y hy
    rw [coordinateCLM_smoothAction A a ha j hy,map_add,map_add,
      coordinateCLM_smoothAction A a ha j hy,coordinateCLM_smoothAction A a ha j hy]
  map_smul' z f := by
    apply forms_ext A
    intro j y hy
    rw [coordinateCLM_smoothAction A a ha j hy,map_smul,map_smul,coordinateCLM_smoothAction A a ha j hy]
    rfl

def smoothActionCLM : Forms A q →L[ℂ] Forms A (p+q) where
  toLinearMap := smoothActionLM A a ha
  cont := by
    let : IsUniformAddGroup ((A.formCover (Fin q)).compatible) := (A.formCover (Fin q)).compatible_uniformAddGroup
    let : IsUniformAddGroup ((A.formCover (Fin (p+q))).compatible) := (A.formCover (Fin (p+q))).compatible_uniformAddGroup
    let : ContinuousSMul ℝ ((A.formCover (Fin q)).compatible) := (A.formCover (Fin q)).compatible_continuousSMul_real
    let : ContinuousSMul ℝ ((A.formCover (Fin (p+q))).compatible) := (A.formCover (Fin (p+q))).compatible_continuousSMul_real
    let : LocallyConvexSpace ℝ ((A.formCover (Fin q)).compatible) := (A.formCover (Fin q)).compatible_locallyConvex_real
    let : LocallyConvexSpace ℝ ((A.formCover (Fin (p+q))).compatible) := (A.formCover (Fin (p+q))).compatible_locallyConvex_real
    let : CompleteSpace ((A.formCover (Fin q)).compatible) := (A.formCover (Fin q)).compatible_complete
    let : CompleteSpace ((A.formCover (Fin (p+q))).compatible) := (A.formCover (Fin (p+q))).compatible_complete
    let : FirstCountableTopology ((A.formCover (Fin q)).compatible) := (A.formCover (Fin q)).compatible_firstCountable
    let : FirstCountableTopology ((A.formCover (Fin (p+q))).compatible) := (A.formCover (Fin (p+q))).compatible_firstCountable
    apply FrechetClosedGraph.continuous_of_graph_closed ((smoothActionLM (q := q) A a ha).restrictScalars ℝ)
    have hc : IsClosed {z : Forms A q × Forms A (p+q) |
        ∀ j (y : (A.chart j).target),coordinateCLM A j y z.2=actionCoordinate A a j y z.1} := by
      simp_rw [ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun y ↦ isClosed_eq
        ((coordinateCLM (p := p+q) A j y).continuous.comp continuous_snd)
        ((actionCoordinate (q := q) A a j y).continuous.comp continuous_fst)
    convert hc using 1
    ext z
    change (z.2=smoothAction A a ha z.1) ↔ ∀ j (y : (A.chart j).target),
      coordinateCLM A j y z.2=actionCoordinate A a j y z.1
    constructor
    · intro h j y
      rw [h,coordinateCLM_smoothAction A a ha j y.property]
    · intro h
      apply forms_ext A
      intro j y hy
      rw [coordinateCLM_smoothAction A a ha j hy]
      exact h j ⟨y,hy⟩

end ANNS.BundleConnection
