module

public import ANNS.ChapterI.ComplexBundleSmoothness

/-! # Real structures of complex bundles and smooth complex coordinate changes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.ComplexBundle

variable {M F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,Module ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace F B)]

instance trivialization_realLinear (e : Trivialization F (π F B)) [e.IsLinear ℂ] :
    e.IsLinear ℝ := by
  refine ⟨fun x hx ↦ ?_⟩
  exact (((e.linear ℂ hx).mk' _).restrictScalars ℝ).isLinear

omit [∀ x,TopologicalSpace (B x)] in
theorem coordChange_restrict (e e' : Trivialization F (π F B))
    [e.IsLinear ℂ] [e'.IsLinear ℂ] {x : M} (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    ((e.coordChangeL ℂ e' x).toContinuousLinearMap.restrictScalars ℝ)=
      (e.coordChangeL ℝ e' x).toContinuousLinearMap := by
  ext v
  exact (e.coordChangeL_apply (R := ℂ) e' hx v).trans
    (e.coordChangeL_apply (R := ℝ) e' hx v).symm

variable [FiberBundle F B] [VectorBundle ℂ F B]

theorem realVectorBundle : VectorBundle ℝ F B := by
  refine { trivialization_linear' := fun e ↦ trivialization_realLinear e
           continuousOn_coordChange' := ?_ }
  intro e e' he he'
  have hc := (ContinuousLinearMap.restrictScalarsIsometry ℂ F F ℝ ℝ).continuous.comp_continuousOn
    (continuousOn_coordChange ℂ e e')
  apply hc.congr
  intro x hx
  exact (coordChange_restrict e e' hx).symm

variable [FiniteDimensional ℂ F]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    [VectorBundle ℝ F B] {n : ℕ∞ω} [ContMDiffVectorBundle n F B I]

theorem smooth_complexCoordChange (e e' : Trivialization F (π F B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    ContMDiffOn I 𝓘(ℝ,F →L[ℂ] F) n
      (fun x ↦ (e.coordChangeL ℂ e' x).toContinuousLinearMap) (e.baseSet ∩ e'.baseSet) := by
  apply contMDiffOn_complexLinearMap I
  apply (contMDiffOn_coordChangeL (IB := I) (n := n) e e').congr
  intro x hx
  exact coordChange_restrict e e' hx

end ANNS.ComplexBundle
