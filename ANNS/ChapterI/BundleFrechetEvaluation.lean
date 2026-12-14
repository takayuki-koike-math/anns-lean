module

public import ANNS.ChapterI.FrechetEvaluationCriteria
public import ANNS.ChapterI.BundleConnectionContinuity

/-! # Closed-graph evaluation criteria for actual coefficient-bundle forms

All tangent and coefficient evaluations determine a native form. This gives
continuity from an arbitrary Frechet source without an assumed chart bound.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.BundleConnection

variable {X E M : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [CompleteSpace X] [FirstCountableTopology X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}

local instance instBundleFrechetModelGroup : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFrechetModelComplex : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFrechetModelReal : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFrechetFiberGroup : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

def formEvaluation (x : M) (v : Fin p → TangentSpace 𝓘(ℝ,E) x) (z : B x) : Forms A p →L[ℂ] ℂ :=
  (SmoothBundle.AdaptedCenters.formFiberEvaluation x v z).comp ((A.formCover (Fin p)).globalEvaluation x)

theorem formEvaluation_ext (f g : Forms A p)
    (h : ∀ x v z,formEvaluation A x v z f=formEvaluation A x v z g) : f=g := by
  apply (A.formCover (Fin p)).glue_injective
  funext x
  ext v z
  exact h x v z

theorem forms_continuous_fromFrechet (L : X →ₗ[ℂ] Forms A p)
    (hL : ∀ x v z,Continuous (fun η ↦ formEvaluation A x v z (L η))) : Continuous L := by
  let : IsUniformAddGroup ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_uniformAddGroup
  let : ContinuousSMul ℝ ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_continuousSMul_real
  let : LocallyConvexSpace ℝ ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_locallyConvex_real
  let : CompleteSpace ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_complete
  let : FirstCountableTopology ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_firstCountable
  apply FrechetClosedGraph.continuous_of_graph_closed (L.restrictScalars ℝ)
  have hclosed : IsClosed {w : X × Forms A p |
      ∀ x v z,formEvaluation A x v z w.2=formEvaluation A x v z (L w.1)} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun v ↦ isClosed_iInter fun z ↦ isClosed_eq
      ((formEvaluation A x v z).continuous.comp continuous_snd) ((hL x v z).comp continuous_fst)
  convert hclosed using 1
  ext w
  change w.2=L w.1 ↔ ∀ x v z,formEvaluation A x v z w.2=formEvaluation A x v z (L w.1)
  exact ⟨fun h x v z ↦ congrArg (formEvaluation A x v z) h,formEvaluation_ext A _ _⟩

theorem supported_continuous_fromFrechet (S : Set M)
    (L : X →ₗ[ℂ] (A.formCover (Fin p)).supported S)
    (hL : ∀ x v z,Continuous (fun η ↦ formEvaluation A x v z (L η).val)) : Continuous L := by
  have h := forms_continuous_fromFrechet A (((A.formCover (Fin p)).supported S).subtype.comp L) hL
  exact h.subtype_mk (fun η ↦ (L η).property)

end ANNS.BundleConnection
