module

public import ANNS.ChapterI.SmoothCoordinateOperators
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Actual bundle coordinate covers for ANNS I.8.14

A cover consists of genuine manifold charts and bundle trivializations, with
compact covers of their coordinate images. Compatibility means equality in the
actual fiber. Its closedness follows from continuous evaluation and the actual
inverse trivialization, hence the compatible families form a Fréchet space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle ChartedSpace IsManifold
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle
open SmoothFunctions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} (B : M → Type*) [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]

/-- The ordinary chart, trivialization, and exhaustion data fixed in ANNS §I.8.6. -/
structure CoordinateCover where
  Index : Type
  countable : Countable Index
  chart : Index → OpenPartialHomeomorph M E
  chart_smooth : ∀ j, chart j ∈ maximalAtlas 𝓘(ℝ,E) ∞ M
  trivialization : Index → Trivialization (Fin r → ℂ) (TotalSpace.proj : TotalSpace (Fin r → ℂ) B → M)
  trivialization_mem : ∀ j, MemTrivializationAtlas (trivialization j)
  source_subset : ∀ j, (chart j).source ⊆ (trivialization j).baseSet
  covers : ∀ x, ∃ j, x ∈ (chart j).source
  compact : ∀ j, CompactCover (chart j).target
  compact_locally : ∀ j, (compact j).CoversLocally

namespace CoordinateCover

variable {B} (C : CoordinateCover (E := E) (r := r) B)

instance : Countable C.Index := C.countable

instance (j : C.Index) : MemTrivializationAtlas (C.trivialization j) := C.trivialization_mem j

abbrev Family := ∀ j : C.Index, Fin r → Space (C.chart j).open_target (C.compact j)

/-- Reconstruct the actual fiber value from one local coordinate family. -/
def localValue (f : C.Family) (j : C.Index) (x : M) : B x :=
  (C.trivialization j).symmₗ ℂ x (fun i ↦ (f j i).val (C.chart j x))

def localEvaluation (j : C.Index) (x : M) (hx : x ∈ (C.chart j).source) : C.Family →L[ℂ] B x :=
  ((C.trivialization j).symmL ℂ x).comp
    (ContinuousLinearMap.pi fun i ↦
      (evaluation (C.chart j).open_target (C.compact j) (C.chart j x)
        ((C.chart j).map_source hx)).comp
          ((ContinuousLinearMap.proj i : (Fin r → Space (C.chart j).open_target (C.compact j))
            →L[ℂ] Space (C.chart j).open_target (C.compact j)).comp
              (ContinuousLinearMap.proj j : C.Family →L[ℂ]
                (Fin r → Space (C.chart j).open_target (C.compact j)))))

theorem localEvaluation_apply (f : C.Family) (j : C.Index) (x : M) (hx : x ∈ (C.chart j).source) :
    C.localEvaluation j x hx f = C.localValue f j x := rfl

def compatible : Submodule ℂ C.Family where
  carrier := {f | ∀ j k (x : ↥((C.chart j).source ∩ (C.chart k).source)),
    C.localValue f j x.val = C.localValue f k x.val}
  zero_mem' := by
    intro j k x
    change (C.trivialization j).symmₗ ℂ x.val 0 = (C.trivialization k).symmₗ ℂ x.val 0
    rw [map_zero,map_zero]
  add_mem' := by
    intro f g hf hg j k x
    change C.localEvaluation j x.val x.property.1 (f+g) =
      C.localEvaluation k x.val x.property.2 (f+g)
    rw [map_add,map_add]
    exact congrArg₂ (· + ·) (hf j k x) (hg j k x)
  smul_mem' := by
    intro a f hf j k x
    change C.localEvaluation j x.val x.property.1 (a • f) =
      C.localEvaluation k x.val x.property.2 (a • f)
    rw [map_smul,map_smul]
    exact congrArg (a • ·) (hf j k x)

theorem compatible_closed : IsClosed (C.compatible : Set C.Family) := by
  change IsClosed {f : C.Family | ∀ j k (x : ↥((C.chart j).source ∩ (C.chart k).source)),
    C.localValue f j x.val = C.localValue f k x.val}
  simp_rw [ofPred_forall]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ isClosed_iInter fun x ↦ ?_
  let : T2Space (B x.val) := FiberBundle.t2Space (Fin r → ℂ) B x.val
  exact isClosed_eq (C.localEvaluation j x.val x.property.1).continuous
    (C.localEvaluation k x.val x.property.2).continuous

instance family_complete : CompleteSpace C.Family := by
  let : ∀ j, CompleteSpace (Space (C.chart j).open_target (C.compact j)) :=
    fun j ↦ completeSpace (C.chart j).open_target (C.compact j) (C.compact_locally j)
  infer_instance

instance compatible_complete : CompleteSpace C.compatible :=
  C.compatible_closed.isComplete.completeSpace_coe

instance compatible_firstCountable : FirstCountableTopology C.compatible :=
  Topology.IsInducing.firstCountableTopology (f := C.compatible.subtype) .subtypeVal

instance compatible_uniformAddGroup : IsUniformAddGroup C.compatible :=
  C.compatible.toAddSubgroup.isUniformAddGroup

/-- Glue an overlap-compatible family to a genuine dependent section. -/
def glue (f : C.compatible) (x : M) : B x :=
  C.localValue f.val (C.covers x).choose x

theorem glue_eq (f : C.compatible) (j : C.Index) {x : M} (hx : x ∈ (C.chart j).source) :
    C.glue f x = C.localValue f.val j x :=
  f.property _ j ⟨x,(C.covers x).choose_spec,hx⟩

/-- Recover each local coordinate from the glued actual section. -/
theorem coordinate_glue (f : C.compatible) (j : C.Index) {y : E}
    (hy : y ∈ (C.chart j).target) :
    (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y)
      (C.glue f ((C.chart j).symm y)) = fun i ↦ (f.val j i).val y := by
  rw [C.glue_eq f j ((C.chart j).map_target hy)]
  dsimp only [localValue]
  rw [(C.trivialization j).linearMapAt_symmₗ (C.source_subset j ((C.chart j).map_target hy)),
    (C.chart j).right_inv hy]

theorem glue_injective : Injective C.glue := by
  intro f g h
  apply Subtype.ext
  funext j i
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ (C.chart j).target
  · have he := congrArg (fun s ↦ (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y)
        (s ((C.chart j).symm y)) i) h
    simpa only [C.coordinate_glue f j hy,C.coordinate_glue g j hy] using he
  · rw [(f.val j i).property.2 y hy,(g.val j i).property.2 y hy]

def globalEvaluation (x : M) : C.compatible →L[ℂ] B x :=
  (C.localEvaluation (C.covers x).choose x (C.covers x).choose_spec).comp C.compatible.subtypeL

theorem globalEvaluation_apply (f : C.compatible) (x : M) :
    C.globalEvaluation x f = C.glue f x := rfl

end CoordinateCover
end ANNS.SmoothBundle
