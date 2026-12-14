module

public import ANNS.ChapterI.AdaptedBundleCover

/-! # Reuse the actual adapted charts for a bundle with the same base domains -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Bundle

namespace ANNS.SmoothBundle.AdaptedCenters

variable {E M F F' : Type*} [NormedAddCommGroup E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {B B' : M → Type*}
    [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [∀ x,TopologicalSpace (B x)]
    [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℂ F B]
    [∀ x,AddCommGroup (B' x)] [∀ x,Module ℂ (B' x)] [∀ x,TopologicalSpace (B' x)]
    [TopologicalSpace (TotalSpace F' B')] [FiberBundle F' B'] [VectorBundle ℂ F' B']
    (A : AdaptedCenters (E := E) F B)
    (hbase : ∀ x,(trivializationAt F' B' x).baseSet=(trivializationAt F B x).baseSet)

abbrev sameBase : AdaptedCenters (E := E) F' B' where
  Index := A.Index
  countable := A.countable
  point := A.point
  covers x := by
    obtain ⟨j,hj⟩ := A.covers x
    exact ⟨j,by simpa only [hbase] using hj⟩

omit [NormedSpace ℂ F] [NormedSpace ℂ F'] [∀ x,Module ℂ (B x)] [VectorBundle ℂ F B]
  [∀ x,Module ℂ (B' x)] [VectorBundle ℂ F' B'] [∀ x,AddCommGroup (B x)]
  [∀ x,AddCommGroup (B' x)]

def sameBaseIndexEquiv : (A.sameBase hbase).Index ≃ A.Index := Equiv.refl _

theorem sameBase_point_index (j : (A.sameBase hbase).Index) :
    (A.sameBase hbase).point j=A.point (A.sameBaseIndexEquiv hbase j) := rfl

theorem sameBase_chart (j : A.Index) : (A.sameBase hbase).chart j=A.chart j := by
  change (chartAt E (A.point j)).restr (trivializationAt F' B' (A.point j)).baseSet=
    (chartAt E (A.point j)).restr (trivializationAt F B (A.point j)).baseSet
  rw [hbase]

theorem sameBase_chart_index (j : (A.sameBase hbase).Index) :
    (A.sameBase hbase).chart j=A.chart (A.sameBaseIndexEquiv hbase j) :=
  A.sameBase_chart hbase j

end ANNS.SmoothBundle.AdaptedCenters
