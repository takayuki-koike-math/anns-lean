module

public import ANNS.ChapterI.ManifoldExteriorContinuity

/-! # Continuous operators on actual scalar form spaces

Point evaluations determine the closed graph of a linear operator between the
already constructed Fréchet spaces. This applies to pullback and multiplication
without assuming any unproved continuity estimate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.ManifoldFormMaps
open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {p : ℕ}

local instance instManifoldFormOperators1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldFormOperators2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldFormOperators3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldFormOperators4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

def scalarEvaluation (x : M) (v : Fin p → TangentSpace 𝓘(ℝ,E) x) : SmoothForms (m := p) A →L[ℂ] ℂ :=
  (SmoothBundle.AdaptedCenters.formFiberEvaluation x v (fun _ ↦ 1)).comp
    ((A.formCover (Fin p)).globalEvaluation x)

def scalarValueCLM (x : M) : SmoothForms (m := p) A →L[ℂ]
    (TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ] ℂ) :=
  (ScalarLineForms.scalarFormEquiv _ _).toContinuousLinearMap.comp
    ((A.formCover (Fin p)).globalEvaluation x)

theorem scalarValueCLM_apply (x : M) (f : SmoothForms (m := p) A) :
    scalarValueCLM A x f=scalarForm A f x := rfl

theorem scalarEvaluation_apply (x : M) (v : Fin p → TangentSpace 𝓘(ℝ,E) x)
    (f : SmoothForms (m := p) A) : scalarEvaluation A x v f=scalarForm A f x v := rfl

theorem scalar_ext (f g : SmoothForms (m := p) A)
    (h : ∀ x v,scalarEvaluation A x v f=scalarEvaluation A x v g) : f=g := by
  apply scalarForm_injective A
  funext x
  apply ContinuousAlternatingMap.ext
  exact h x

variable {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    {q : ℕ}

local instance instManifoldFormOperators5 : NormedAddCommGroup (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin q)) := inferInstance
local instance instManifoldFormOperators6 : NormedSpace ℂ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin q)) := inferInstance
local instance instManifoldFormOperators7 : NormedSpace ℝ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin q)) := inferInstance
local instance instManifoldFormOperators8 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := V) (Trivial N (Fin 1 → ℂ)) (Fin q) x) :=
  fun _ ↦ inferInstance

theorem continuous_of_scalarEvaluations (L : SmoothForms (m := p) A →ₗ[ℂ] SmoothForms (m := q) D)
    (hL : ∀ x v,Continuous (fun f ↦ scalarEvaluation D x v (L f))) : Continuous L := by
  let : IsUniformAddGroup ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_uniformAddGroup
  let : IsUniformAddGroup ((D.formCover (Fin q)).compatible) := (D.formCover (Fin q)).compatible_uniformAddGroup
  let : ContinuousSMul ℝ ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_continuousSMul_real
  let : ContinuousSMul ℝ ((D.formCover (Fin q)).compatible) := (D.formCover (Fin q)).compatible_continuousSMul_real
  let : LocallyConvexSpace ℝ ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_locallyConvex_real
  let : LocallyConvexSpace ℝ ((D.formCover (Fin q)).compatible) := (D.formCover (Fin q)).compatible_locallyConvex_real
  let : CompleteSpace ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_complete
  let : CompleteSpace ((D.formCover (Fin q)).compatible) := (D.formCover (Fin q)).compatible_complete
  let : FirstCountableTopology ((A.formCover (Fin p)).compatible) := (A.formCover (Fin p)).compatible_firstCountable
  let : FirstCountableTopology ((D.formCover (Fin q)).compatible) := (D.formCover (Fin q)).compatible_firstCountable
  apply FrechetClosedGraph.continuous_of_graph_closed (L.restrictScalars ℝ)
  have hc : IsClosed {z : SmoothForms (m := p) A × SmoothForms (m := q) D |
      ∀ x v,scalarEvaluation D x v z.2=scalarEvaluation D x v (L z.1)} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun v ↦ isClosed_eq
      ((scalarEvaluation D x v).continuous.comp continuous_snd) ((hL x v).comp continuous_fst)
  convert hc using 1
  ext z
  change z.2=L z.1 ↔ ∀ x v,scalarEvaluation D x v z.2=scalarEvaluation D x v (L z.1)
  exact ⟨fun h x v ↦ congrArg (scalarEvaluation D x v) h,scalar_ext D _ _⟩

end ANNS.ManifoldFormMaps
