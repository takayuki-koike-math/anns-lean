module

public import ANNS.ChapterIII.RadialRetraction
public import ANNS.ChapterIII.AnalyticNeighborhood

/-! # ANNS III.2.56 for subsets admitting a radial model -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Set Function Filter TopologicalSpace Topology
open scoped Classical unitInterval
namespace ANNS.ChapterIII.Triangulations

open ANNS.ChapterII.FaceNeighborhood

variable {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {S : Set X}

open ChapterII.Transition.FlatClass.Extension
open ComplexGeometry.AnalyticGeometry
open scoped ANNS.CousinData.Flat

theorem neighborhoods_of_cofinal_strong
    (h : ∀ W ∈ 𝓝ˢ S, ∃ N : Opens X, (N : Set X) ⊆ W ∧ Nonempty (StrongRetraction S N)) :
    Neighborhoods S := by
  intro W hw
  obtain ⟨N,hn,⟨s⟩⟩ := h W hw
  refine ⟨N,hn,⟨s⟩,unique_of_retraction (X := TopCat.of X) s (1:ℂ) ?_,
    unique_of_retraction (X := TopCat.of X) s (1:ℂ) ?_,
    fun G => unique_of_retraction (X := TopCat.of X) s (1:ℂ) ?_⟩
  · intro a b e
    apply Subtype.ext
    change (a : ℂ) * 1 = (b : ℂ) * 1 at e
    simpa only [mul_one] using e
  · intro a b e
    apply Units.ext
    change (a : ℂ) * 1 = (b : ℂ) * 1 at e
    simpa only [mul_one] using e
  · intro a b e
    apply Subtype.ext
    apply Units.ext
    change (a.val : ℂ) * 1 = (b.val : ℂ) * 1 at e
    simpa only [mul_one] using e

theorem neighborhoods_of_open (hs : IsOpen S) : Neighborhoods S := by
  apply neighborhoods_of_cofinal_strong
  intro W hw
  refine ⟨⟨S,hs⟩,subset_of_mem_nhdsSet hw,⟨?_⟩⟩
  exact ⟨Subset.rfl,ContinuousMap.id _,rfl,
    ContinuousMap.HomotopyRel.refl _ _⟩

theorem Radial.cofinal (r : Radial S V) : Neighborhoods S := by
  apply neighborhoods_of_cofinal_strong
  intro W hw
  obtain ⟨U,hu,hs,hsub⟩ := mem_nhdsSet_iff_exists.mp hw
  exact ⟨⟨_,r.neighborhood_open hu⟩,r.neighborhood_sub.trans hsub,⟨r.strong hs⟩⟩

end ANNS.ChapterIII.Triangulations
