module

public import ANNS.ChapterI.OpenCompactCover
public import ANNS.ChapterI.FiniteBundleCover
public import Mathlib.Topology.Compactness.Lindelof

/-! # Countable bundle covers adapted to the actual chart and fiber trivialization

The centers and compact coordinate covers are constructed. Each chart is the
standard chart restricted to the coefficient trivialization's base set.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Bundle Topology ChartedSpace IsManifold
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : M → Type*) [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace F B)]
    [FiberBundle F B] [VectorBundle ℂ F B]

structure AdaptedCenters where
  Index : Type
  countable : Countable Index
  point : Index → M
  covers : ∀ x,∃ j,x ∈ (chartAt E (point j)).source ∩ (trivializationAt F B (point j)).baseSet

omit [NormedSpace ℝ E] [NormedSpace ℂ F] [∀ x,Module ℂ (B x)] [VectorBundle ℂ F B]
  [∀ x,AddCommGroup (B x)] in
theorem nonempty_adaptedCenters [SigmaCompactSpace M] : Nonempty (AdaptedCenters (E := E) F B) := by
  let U : M → Set M := fun x ↦ (chartAt E x).source ∩ (trivializationAt F B x).baseSet
  have hU : ∀ x,IsOpen (U x) := fun x ↦ (chartAt E x).open_source.inter
    (trivializationAt F B x).open_baseSet
  have hc : univ ⊆ ⋃ x,U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,mem_chart_source E x,mem_baseSet_trivializationAt F B x⟩
  obtain ⟨s,hs,hcov⟩ := isLindelof_univ.elim_countable_subcover U hU hc
  let _ : Countable s := hs.to_subtype
  let _ : Countable (Shrink.{0} s) := Countable.of_equiv s (equivShrink.{0} s)
  refine ⟨⟨Shrink.{0} s,inferInstance,fun j ↦ ((equivShrink.{0} s).symm j).val,?_⟩⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
  refine ⟨equivShrink.{0} s ⟨y,hy⟩,?_⟩
  simpa only [Equiv.symm_apply_apply] using hxy

namespace AdaptedCenters
variable {F B} (A : AdaptedCenters (E := E) F B)

instance : Countable A.Index := A.countable

def chart (j : A.Index) : OpenPartialHomeomorph M E :=
  (chartAt E (A.point j)).restr (trivializationAt F B (A.point j)).baseSet

omit [NormedSpace ℝ E] [NormedSpace ℂ F] [∀ x,Module ℂ (B x)] [VectorBundle ℂ F B]
  [∀ x,AddCommGroup (B x)] in
theorem chart_source (j : A.Index) :
    (A.chart j).source=(chartAt E (A.point j)).source ∩ (trivializationAt F B (A.point j)).baseSet := by
  simp only [chart,OpenPartialHomeomorph.restr_source,
    (trivializationAt F B (A.point j)).open_baseSet.interior_eq]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

def modelCover : ModelCoordinateCover (E := E) F B where
  Index := A.Index
  countable := A.countable
  chart := A.chart
  chart_smooth j := restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ,E))
    (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (A.point j))
    (trivializationAt F B (A.point j)).open_baseSet
  trivialization j := trivializationAt F B (A.point j)
  trivialization_mem _ := inferInstance
  source_subset j := by rw [A.chart_source]; exact inter_subset_right
  covers x := by simpa only [A.chart_source] using A.covers x
  compact j := SmoothFunctions.openCompactCover (A.chart j).open_target
  compact_locally j := SmoothFunctions.openCompactCover_locally (A.chart j).open_target

end AdaptedCenters
end ANNS.SmoothBundle
