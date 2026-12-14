module

public import ANNS.ChapterI.SmoothBundleTestTopology
public import ANNS.ChapterI.MeasurableBundleCoordinates

/-! # Compact coordinate evaluation of actual smooth bundle sections

Restriction to a compact subset of a chart is continuous into the uniform
norm. This supplies the order-zero controls used by global integral currents.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)

def coordinateValue (f : C.compatible) (j : C.Index) (y : E) : Fin r → ℂ :=
  fun i ↦ (f.val j i).val y

theorem coordinateValue_smooth (f : C.compatible) (j : C.Index) :
    ContDiffOn ℝ ∞ (C.coordinateValue f j) (C.chart j).target :=
  contDiffOn_pi.mpr (fun i ↦ (f.val j i).property.1)

def coordinateEvaluation (j : C.Index) (y : E) : C.compatible →L[ℂ] (Fin r → ℂ) :=
  ((C.trivialization j).continuousLinearMapAt ℂ ((C.chart j).symm y)).comp
    (C.globalEvaluation ((C.chart j).symm y))

theorem coordinateEvaluation_apply (f : C.compatible) (j : C.Index) {y : E}
    (hy : y ∈ (C.chart j).target) :
    C.coordinateEvaluation j y f=C.coordinateValue f j y := C.coordinate_glue f j hy

def chartCompactLM (j : C.Index) (L : Compacts E) (hL : (L : Set E) ⊆ (C.chart j).target) :
    C.compatible →ₗ[ℂ] C(L,Fin r → ℂ) where
  toFun f := ⟨fun y ↦ C.coordinateValue f j y,
    (C.coordinateValue_smooth f j).continuousOn.comp_continuous continuous_subtypeVal
      (fun y ↦ hL y.property)⟩
  map_add' f g := by ext y i; rfl
  map_smul' z f := by ext y i; rfl

def chartCompact (j : C.Index) (L : Compacts E) (hL : (L : Set E) ⊆ (C.chart j).target) :
    C.compatible →L[ℂ] C(L,Fin r → ℂ) where
  toLinearMap := C.chartCompactLM j L hL
  cont := by
    apply FrechetClosedGraph.continuous_of_graph_closed ((C.chartCompactLM j L hL).restrictScalars ℝ)
    have hc : IsClosed {z : C.compatible × C(L,Fin r → ℂ) |
        ∀ y : L,z.2 y=C.coordinateEvaluation j y z.1} := by
      simp_rw [ofPred_forall]
      exact isClosed_iInter fun y ↦ isClosed_eq
        ((show Continuous (fun f : C(L,Fin r → ℂ) ↦ f y) from continuous_eval_const y).comp continuous_snd)
        ((C.coordinateEvaluation j y).continuous.comp continuous_fst)
    convert hc using 1
    ext z
    change (z.2=C.chartCompactLM j L hL z.1) ↔ ∀ y : L,z.2 y=C.coordinateEvaluation j y z.1
    constructor
    · intro h y
      rw [C.coordinateEvaluation_apply z.1 j (hL y.property)]
      exact congrArg (fun f : C(L,Fin r → ℂ) ↦ f y) h
    · intro h
      apply ContinuousMap.ext
      intro y
      exact (h y).trans (C.coordinateEvaluation_apply z.1 j (hL y.property))

theorem coordinateValue_zero_of_supported {K : Set M} (f : C.compatible)
    (hf : f ∈ C.supported K) (j : C.Index) {y : E} (hy : y ∈ (C.chart j).target)
    (hx : (C.chart j).symm y ∉ K) : C.coordinateValue f j y=0 := by
  rw [← C.coordinateEvaluation_apply f j hy]
  change (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y)
    (C.globalEvaluation ((C.chart j).symm y) f)=0
  rw [hf _ hx,map_zero]

theorem coordinateValue_transition (f : C.compatible) (j k : C.Index) {y : E}
    (hy : y ∈ (C.mixedTransition C j k).source) :
    C.coordinateValue f j y=
      (C.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y)
        (C.coordinateValue f k (C.mixedTransition C j k y)) := by
  have hj := C.source_subset j ((C.chart j).map_target hy.1)
  have hk : (C.chart j).symm y ∈ (C.trivialization k).baseSet := C.source_subset k hy.2
  change (fun i ↦ (f.val j i).val y)=_
  rw [← C.coordinate_glue f j hy.1]
  change _=(C.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y)
    (fun i ↦ (f.val k i).val (C.mixedTransition C j k y))
  rw [← C.coordinate_glue f k ((C.mixedTransition C j k).mapsTo hy).1,
    C.mixedTransition_inverse C j k hy,
    Trivialization.coordChangeL_apply (R := ℂ) _ _ ⟨hk,hj⟩,
    ← (C.trivialization k).symmₗ_apply (R := ℂ) hk,
    (C.trivialization k).symmₗ_linearMapAt hk]
  exact congrFun ((C.trivialization j).coe_linearMapAt_of_mem hj) _

end ANNS.SmoothBundle.CoordinateCover
