module

public import ANNS.ChapterI.ManifoldFormOperators
public import ANNS.ChapterI.ScalarExteriorProduct

/-! # Smooth positive-degree forms multiply genuine manifold form spaces

The operator is the actual shuffle wedge on tangent spaces. Its smoothness,
Fréchet continuity and support bounds are derived, not assumed.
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
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) {p q : ℕ}

local instance instManifoldSmoothWedge1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothWedge2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothWedge3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothWedge4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance
local instance instManifoldSmoothWedgeTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance instManifoldSmoothWedgeTangentReal (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)
local instance instManifoldSmoothWedgeTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

def sectionWedge (α : Section (E := E) (M := M) p) (β : Section (E := E) (M := M) q) :
    Section (E := E) (M := M) (p+q) := fun x ↦ ScalarExteriorProduct.wedge (α x) (β x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem coordinate_sectionWedge (c : OpenPartialHomeomorph M E)
    (α : Section (E := E) (M := M) p) (β : Section (E := E) (M := M) q) (y : E) :
    coordinate c (sectionWedge α β) y=
      ScalarExteriorProduct.wedge (coordinate c α y) (coordinate c β y) :=
  (ScalarExteriorProduct.wedge_pullback (ChartTangentMaps.inverseTangent c y) (α (c.symm y)) (β (c.symm y))).symm

variable (α : Section (E := E) (M := M) p)
    (hα : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) α) (A.chart j).target)

def smoothWedge (f : SmoothForms (m := q) A) : SmoothForms (m := p+q) A :=
  ofScalarSection A (sectionWedge α (scalarForm A f)) (by
    intro j
    exact (ScalarExteriorProduct.wedge_smooth _ _ (hα j) (coordinate_smooth A f j)).congr
      (fun y _ ↦ coordinate_sectionWedge (A.chart j) α (scalarForm A f) y))

theorem smoothWedge_scalarForm (f : SmoothForms (m := q) A) :
    scalarForm A (smoothWedge A α hα f)=sectionWedge α (scalarForm A f) :=
  scalarForm_ofScalarSection A _ _

theorem scalarValue_smoothWedge (f : SmoothForms (m := q) A) (x : M) :
    scalarValueCLM A x (smoothWedge A α hα f)=
      ScalarExteriorProduct.wedgeCLM (α x) (scalarValueCLM A x f) := by
  rw [scalarValueCLM_apply,smoothWedge_scalarForm]
  rfl

def smoothWedgeLM : SmoothForms (m := q) A →ₗ[ℂ] SmoothForms (m := p+q) A where
  toFun := smoothWedge A α hα
  map_add' f g := by
    apply scalarForm_injective A
    funext x
    change scalarValueCLM A x (smoothWedge A α hα (f+g))=scalarValueCLM A x (smoothWedge A α hα f+smoothWedge A α hα g)
    rw [scalarValue_smoothWedge,map_add,map_add,map_add,scalarValue_smoothWedge,scalarValue_smoothWedge]
  map_smul' z f := by
    apply scalarForm_injective A
    funext x
    change scalarValueCLM A x (smoothWedge A α hα (z • f))=scalarValueCLM A x (z • smoothWedge A α hα f)
    rw [scalarValue_smoothWedge,map_smul,map_smul,map_smul,scalarValue_smoothWedge]

def smoothWedgeCLM : SmoothForms (m := q) A →L[ℂ] SmoothForms (m := p+q) A where
  toLinearMap := smoothWedgeLM A α hα
  cont := continuous_of_scalarEvaluations A A _ (by
    intro x v
    have he : (fun f ↦ scalarEvaluation A x v (smoothWedgeLM A α hα f))=
        (ExteriorPairing.evaluate v).comp ((ScalarExteriorProduct.wedgeCLM (α x)).comp (scalarValueCLM A x)) := by
      funext f
      exact congrArg (fun a ↦ a v) (scalarValue_smoothWedge A α hα f x)
    rw [he]
    exact ContinuousLinearMap.continuous _)

theorem smoothWedge_supported {K : Set M} (f : SmoothForms (m := q) A)
    (hf : f ∈ (A.formCover (Fin q)).supported K) :
    smoothWedge A α hα f ∈ (A.formCover (Fin (p+q))).supported K := by
  intro x hx
  apply (ScalarLineForms.scalarFormEquiv _ _).injective
  rw [map_zero]
  change scalarValueCLM A x (smoothWedge A α hα f)=0
  rw [scalarValue_smoothWedge]
  have hz : scalarValueCLM A x f=0 := by
    change ScalarLineForms.scalarFormEquiv _ _ ((A.formCover (Fin q)).globalEvaluation x f)=0
    rw [hf x hx,map_zero]
  rw [hz,map_zero]

end ANNS.ManifoldFormMaps
