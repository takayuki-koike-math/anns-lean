module

public import ANNS.ChapterI.VectorTestFunctionTopology
public import ANNS.ChapterI.ManifoldFormOperators
public import ANNS.ChapterI.SmoothBundleSupported

/-! # Evaluation criteria with an arbitrary Frechet source

The closed graph theorem applies equally to fixed-support Euclidean maps
and genuine native manifold forms. These criteria let the chart comparison
use the already constructed topologies on both sides.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace Bundle
open scoped ContDiff Manifold Distributions

namespace ANNS.SmoothVectorSupported

variable {X E F : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [CompleteSpace X] [FirstCountableTopology X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (K : Compacts E)

theorem continuous_fromFrechet (L : X →ₗ[ℂ] Space (F := F) K)
    (hL : ∀ x,Continuous (fun η ↦ L η x)) : Continuous L := by
  let : CompleteSpace (Space (F := F) K) := completeSpace K
  let : FirstCountableTopology (Space (F := F) K) := firstCountable K
  apply FrechetClosedGraph.continuous_of_graph_closed (L.restrictScalars ℝ)
  have hc : IsClosed {z : X × Space (F := F) K | ∀ x,z.2 x=L z.1 x} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq
      ((show Continuous (fun η : Space (F := F) K ↦ η x) from continuous_eval_const x).comp continuous_snd)
      ((hL x).comp continuous_fst)
  convert hc using 1
  ext z
  change z.2=L z.1 ↔ ∀ x,z.2 x=L z.1 x
  exact ⟨fun h x ↦ congrArg (fun η : Space (F := F) K ↦ η x) h,ContDiffMapSupportedIn.ext⟩

end ANNS.SmoothVectorSupported

namespace ANNS.ManifoldFormMaps
open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable {X E M : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [CompleteSpace X] [FirstCountableTopology X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {p : ℕ} (S : Set M)

local instance instFrechetEvaluationCriteria1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFrechetEvaluationCriteria2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFrechetEvaluationCriteria3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFrechetEvaluationCriteria4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance

omit S in
theorem scalar_continuous_fromFrechet (L : X →ₗ[ℂ] SmoothForms (m := p) A)
    (hL : ∀ x v,Continuous (fun η ↦ scalarEvaluation A x v (L η))) : Continuous L := by
  let : IsUniformAddGroup ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_uniformAddGroup
  let : ContinuousSMul ℝ ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_continuousSMul_real
  let : LocallyConvexSpace ℝ ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_locallyConvex_real
  let : CompleteSpace ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_complete
  let : FirstCountableTopology ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_firstCountable
  apply FrechetClosedGraph.continuous_of_graph_closed (L.restrictScalars ℝ)
  have hc : IsClosed {z : X × SmoothForms (m := p) A |
      ∀ x v,scalarEvaluation A x v z.2=scalarEvaluation A x v (L z.1)} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun v ↦ isClosed_eq
      ((scalarEvaluation A x v).continuous.comp continuous_snd)
      ((hL x v).comp continuous_fst)
  convert hc using 1
  ext z
  change z.2=L z.1 ↔ ∀ x v,scalarEvaluation A x v z.2=scalarEvaluation A x v (L z.1)
  exact ⟨fun h x v ↦ congrArg (scalarEvaluation A x v) h,scalar_ext A _ _⟩

theorem supported_continuous_fromFrechet (L : X →ₗ[ℂ] (A.formCover (Fin p)).supported S)
    (hL : ∀ x v,Continuous (fun η ↦ scalarEvaluation A x v (L η).val)) : Continuous L := by
  have hc := scalar_continuous_fromFrechet A (((A.formCover (Fin p)).supported S).subtype.comp L) hL
  exact hc.subtype_mk (fun η ↦ (L η).property)

end ANNS.ManifoldFormMaps
