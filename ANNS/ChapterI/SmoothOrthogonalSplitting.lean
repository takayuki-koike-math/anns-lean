module

public import ANNS.ChapterI.BundleRightInverse

/-! # I.8.5. Smooth right inverse in nontrivial bundles with any prescribed metric -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.OrthogonalSplitting

open Bundle
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

variable {X : Type*} [TopologicalSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : X → Type*} [∀ x,AddCommGroup (V x)] [∀ x,TopologicalSpace (V x)]
    [∀ x,Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : X → Type*} [∀ x,AddCommGroup (W x)] [∀ x,TopologicalSpace (W x)]
    [∀ x,Module ℝ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℝ G W]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

def SmoothHom (H F G : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
    (b : (x : X) → V x →L[ℝ] W x) :=
  ContMDiff 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,F →L[ℝ] G)) ∞
    (fun x ↦ (⟨x,b x⟩ : TotalSpace (F →L[ℝ] G) (fun y ↦ V y →L[ℝ] W y)))

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H X]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (g : Metric H F V) {b : (x : X) → V x →L[ℝ] W x}

theorem splitting_with_metric (hs : SmoothHom H F G b) (hb : ∀ x,Surjective (b x)) :
    ∃ S : (x : X) → W x →L[ℝ] V x, SmoothHom H G F S ∧
      ∀ x w,OrthogonalLift (b x) (g.inner x) w (S x w) := by
  let S (x : X) := liftAt g.inner b F G x x
  have hF := FiberBundle.mem_baseSet_trivializationAt F V
  have hG := FiberBundle.mem_baseSet_trivializationAt G W
  refine ⟨S,?_,fun x w ↦ liftAt_spec g.inner b (metric_good g x) (hb x) (hF x) (hG x) w⟩
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id,?_⟩
  change ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,G →L[ℝ] F) ∞ (homAt G F S p) p
  have ht := hs p
  rw [contMDiffAt_hom_bundle] at ht
  have hd : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,F →L[ℝ] G) ∞ (homAt F G b p) p := ht.2
  have hm := formula_smooth_at (metric_smooth g p) hd (matrixAt_positive (metric_good g p) (hF p))
    (homAt_onto b (hb p) (hF p) (hG p))
  apply hm.congr_of_eventuallyEq
  filter_upwards [(trivializationAt F V p).open_baseSet.mem_nhds (hF p),
    (trivializationAt G W p).open_baseSet.mem_nhds (hG p)] with x hx hy
  exact lift_coordinates g.inner b (metric_good g x) (hb x) hx hy

end ANNS.OrthogonalSplitting
