module

public import ANNSUedaBridge.WeightSection
public import ANNSUedaBridge.DilationSeries

/-! # ANNS IV.3.3. Taylor summation in the compact-open space of holomorphic sections. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Metric Homogeneous
open scoped ContDiff Manifold
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens X} {x : X} {n : ℕ}

open Functions
open scoped Functions Panels
namespace Dilation
variable (d : Dilation C)

theorem uniform_part (f : space U) (h : V ≤ d.tube U) (K : Set V) (hk : IsCompact K) :
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun x : V => ev x.val x.property (∑ n ∈ s,d.part n h f))
      (fun x : V => ev x.val ((h.trans (d.tube_le U)) x.property) f) atTop K := by
  let g : ℂ → V → ℂ := fun t y => lift f.val (d.act t y.val)
  have hf : ∀ y ∈ K,DifferentiableOn ℂ (fun t => g t y) (closedBall 0 2) :=
    fun y _ _ ht => (d.line_regular f (d.sweep (h y.property) ht)).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (uncurry g) (sphere (0:ℂ) 2 ×ˢ K) :=
    (regular f).continuousOn.comp
      (d.hol.continuous.comp (continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd))).continuousOn
      (fun z hz => d.sweep (h z.2.property) (sphere_subset_closedBall hz.1))
  simp only [map_sum,d.part_apply]
  refine (uniform hk hc hf).congr_right ?_
  intro y _
  exact (congrArg (lift f.val) (d.one y.val)).trans (value f _)

theorem converges (f : space U) (h : V ≤ d.tube U) :
    HasSum (fun n => d.part n h f) (restrictMap (h.trans (d.tube_le U)) f) := by
  unfold HasSum
  apply Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr (d.uniform_part f h)

end Dilation
end
end ANNS.ChapterIV.JetTopology
