module

public import ANNS.ChapterI.AdaptedBundleCover
public import ANNS.ChapterI.ChartTangentMaps

/-! # The adapted chart inverse derivative is the actual tangent trivialization -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.AdaptedCenters

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace F B)]
    [FiberBundle F B] [VectorBundle ℂ F B]
    (A : AdaptedCenters (E := E) F B)

omit [NormedSpace ℂ F] [∀ x,Module ℂ (B x)] [VectorBundle ℂ F B]
  [∀ x,AddCommGroup (B x)] in
theorem inverseTangent_eq_symmL (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    ChartTangentMaps.inverseTangent (A.chart j) y=
      (trivializationAt E (TangentSpace 𝓘(ℝ,E)) (A.point j)).symmL ℝ ((A.chart j).symm y) := by
  have hx : (A.chart j).symm y ∈ (chartAt E (A.point j)).source :=
    ((A.chart_source j) ▸ (A.chart j).map_target hy).1
  have hxy : chartAt E (A.point j) ((A.chart j).symm y)=y := (A.chart j).right_inv hy
  have h := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ,E)) hx
  simp only [mfld_simps,mfderivWithin_univ] at h
  rw [hxy] at h
  exact h.symm

end ANNS.SmoothBundle.AdaptedCenters
