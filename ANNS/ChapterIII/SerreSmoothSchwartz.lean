module

public import ANNS.ChapterIII.SerreJetNeighborhood
public import ANNS.ChapterI.OpenCompactCover

/-! # ANNS III.2.132. The Schwartz property of the smooth function spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology Bornology ANNS.SmoothFunctions
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} (hU : IsOpen U) (K : CompactCover U)

variable [FiniteDimensional ℝ E]

theorem smooth_schwartz (hK : ∀ j, K.sets j ⊆ interior (K.sets (j+1))) :
    IsSchwartz (Space hU K) := by
  refine schwartz_of_coordinates (fullJet hU K) (fullJet_isInducing hU K) (map_zero _) ?_
  rintro ⟨j,m⟩ V hV
  let S (i : ℕ × ℕ) : Set (Space hU K) := {f | seminorm hU K i f < 1}
  have hs (i) : S i ∈ 𝓝 (0 : Space hU K) :=
    (isOpen_lt ((withSeminorms hU K).continuous_seminorm i) continuous_const).mem_nhds
      (by simp)
  refine thin_of_compact_control (E := Space hU K) (Y := C(↑(K.sets j), E [×m]→L[ℝ] ℂ)) (U := V)
    (jetLinearMap hU K j m)
    (inter_mem (hs (j,m)) (hs (j+1,m+1))) ?_ hV
  exact jet_control_compact_closure hU K j m (hK j) (fun _ h => h.1) (fun _ h => h.2)

theorem open_smooth_schwartz : IsSchwartz (Space hU (openCompactCover hU)) := by
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  apply smooth_schwartz
  rintro j x ⟨y,hy,rfl⟩
  exact mem_interior_iff_mem_nhds.mpr
    (hU.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds
      (mem_interior_iff_mem_nhds.mp ((CompactExhaustion.choice U).subset_interior_succ j hy)))

end ANNS.ChapterIII.SupportDuality

