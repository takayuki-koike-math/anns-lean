module

public import ANNS.ChapterI.SmoothModelMaps
public import ANNS.ChapterI.HorizontalHolonomy

/-! # I.8.68. Smooth manifold charts for the original flat bundle with manifold fiber -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

open Bundle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [MulAction G F] (c : Cocycle ι X G)
variable [TopologicalSpace F] [ContinuousSMul G F]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H F]
    [IsManifold 𝓘(ℝ,H) ∞ F] (hc : c.IsFlat) (ha : ∀ g : G, ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ (fun v : F ↦ g • v))


@[instance_reducible] def flatProductCharted (E H X F : Type*) [TopologicalSpace E]
    [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace F] [ChartedSpace E X]
    [ChartedSpace H F] : ChartedSpace (E × H) (X × F) := prodChartedSpace E X H F

attribute [local instance] flatProductCharted

theorem flatProductSmooth : IsManifold 𝓘(ℝ,E × H) ∞ (X × F) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod X F

abbrev flatChart (i : ι) := (c.localTrivialization (F := F) i).toOpenPartialHomeomorph

variable (E) in
def smoothPresentation (hc : c.IsFlat)
    (ha : ∀ g : G, ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ (fun v : F ↦ g • v)) :
    SmoothModels.Presentation ι (E × H) (c.TotalSpace (F := F)) (X × F) where
  piece := c.flatChart
  covers z := by
    obtain ⟨i,hi⟩ := c.cover (c.projection z)
    exact ⟨i,(c.localTrivialization i).mem_source.mpr hi⟩
  changes i j := by
    rintro ⟨x,v⟩ h
    have hi : x ∈ c.U i := h.1.1
    have hj : x ∈ c.U j := h.2
    let T (p : X × F) := (p.1,c.transition j i x • p.2)
    have ht : ContMDiff 𝓘(ℝ,E × H) 𝓘(ℝ,E × H) ∞ T := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_fst.prodMk ((ha _).comp contMDiff_snd)
    apply ContMDiffAt.contMDiffWithinAt
    apply ht.contMDiffAt.congr_of_eventuallyEq
    have hp : Tendsto Prod.fst (𝓝 (x,v)) (𝓝 x) := continuous_fst.tendsto _
    filter_upwards [hp.eventually ((c.isOpen_U i).eventually_mem hi),
      hp.eventually ((c.isOpen_U j).eventually_mem hj),
      hp.eventually (c.flat_transition_germ hc j i hj hi)] with p hpi hpj he
    exact (c.localTrivialization_transition j i hpj hpi p.2).trans
      (congrArg (fun g : G ↦ (p.1,g • p.2)) he)

end ANNS.CousinData.Cocycle
