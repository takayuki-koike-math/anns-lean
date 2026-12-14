module

public import ANNS.ChapterI.ExteriorAction
public import ANNS.ChapterI.BundleConnectionContinuity
public import ANNS.ChapterI.BundleFormalAdjoint

/-! # Exterior multiplication on nontrivial bundles and their duals

The trivialization and inverse tangent commute with the shuffle product.
Thus both the primal and dual outputs are actual smooth sections.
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

local instance instBwSecModelGroup (p : ℕ) :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBwSecModelComplex (p : ℕ) :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBwSecModelReal (p : ℕ) :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBwSecFiberGroup (p : ℕ) :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

local instance instBwSecTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance instBwSecTangentReal (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)
local instance instBwSecTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

variable (a : ManifoldExteriorDerivative.Section (E := E) (M := M) p)
    (ha : ∀ j,ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) a) (A.chart j).target)

def scalarWedge (b : Section (E := E) (B := B) q) : Section (E := E) (B := B) (p+q) :=
  fun x ↦ ExteriorAction.act (a x) (b x)

def primalWedge (b : Primal.Section (E := E) (B := B) q) :
    Primal.Section (E := E) (B := B) (p+q) :=
  fun x ↦ ExteriorAction.act (a x) (b x)

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem primalWedge_coordinate (b : Primal.Section (E := E) (B := B) q) (j : A.Index) (y : E) :
    Primal.coordinate A (primalWedge a b) j y =
      ExteriorAction.act (ManifoldExteriorDerivative.coordinate (A.chart j) a y)
        (Primal.coordinate A b j y) := by
  let j' : A.coefficientCover.Index := j
  have : MemTrivializationAtlas (A.coefficientCover.trivialization j') :=
    A.coefficientCover.trivialization_mem j'
  exact ExteriorAction.act_natural (ChartTangentMaps.inverseTangent (A.chart j) y)
    ((A.coefficientCover.trivialization j').continuousLinearMapAt ℂ ((A.chart j).symm y))
    _ _

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem scalarWedge_coordinate (b : Section (E := E) (B := B) q) (j : A.Index) (y : E) :
    coordinate A (scalarWedge a b) j y =
      ExteriorAction.act (ManifoldExteriorDerivative.coordinate (A.chart j) a y)
        (coordinate A b j y) :=
  ExteriorAction.act_natural (ChartTangentMaps.inverseTangent (A.chart j) y)
    (A.coefficientCover.dualCoordinateMap j ((A.chart j).symm y)) _ _

include ha in
omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem primalWedge_smooth (b : Primal.Section (E := E) (B := B) q)
    (hb : ∀ j,ContDiffOn ℝ ∞ (Primal.coordinate A b j) (A.chart j).target) (j : A.Index) :
    ContDiffOn ℝ ∞ (Primal.coordinate A (primalWedge a b) j) (A.chart j).target :=
  (ExteriorAction.smooth _ _ (ha j) (hb j)).congr (fun y _ ↦ primalWedge_coordinate A a b j y)

def smoothAction (f : Forms A q) : Forms A (p+q) :=
  ofSection A (scalarWedge a ((A.formCover (Fin q)).glue f)) (by
    intro j
    exact (ExteriorAction.smooth _ _ (ha j) (coordinate_smooth A f j)).congr
      (fun y _ ↦ scalarWedge_coordinate A a _ j y))

theorem glue_smoothAction (f : Forms A q) :
    (A.formCover (Fin (p+q))).glue (smoothAction A a ha f) =
      scalarWedge a ((A.formCover (Fin q)).glue f) :=
  glue_ofSection A _ _

def actionCoordinate (j : A.Index) (y : E) : Forms A q →L[ℂ]
    ConnectionForms.Form E ((Fin r → ℂ) →L[ℂ] ℂ) (p+q) :=
  (ExteriorAction.actCLM (ManifoldExteriorDerivative.coordinate (A.chart j) a y)).comp
    (coordinateCLM A j y)

theorem coordinateCLM_smoothAction (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) (f : Forms A q) :
    coordinateCLM A j y (smoothAction A a ha f)=actionCoordinate A a j y f := by
  rw [coordinateCLM_apply A j hy,glue_smoothAction,scalarWedge_coordinate,
    actionCoordinate,ContinuousLinearMap.comp_apply,coordinateCLM_apply A j hy]
  rfl

theorem smoothAction_supported (f : Forms A q) {L : Set M}
    (hf : f ∈ (A.formCover (Fin q)).supported L) :
    smoothAction A a ha f ∈ (A.formCover (Fin (p+q))).supported L := by
  intro x hx
  have hz : (A.formCover (Fin q)).glue f x=0 := hf x hx
  change (A.formCover (Fin (p+q))).glue (smoothAction A a ha f) x=0
  rw [glue_smoothAction,scalarWedge,hz]
  exact map_zero (ExteriorAction.actLM (a x))

end ANNS.BundleConnection
