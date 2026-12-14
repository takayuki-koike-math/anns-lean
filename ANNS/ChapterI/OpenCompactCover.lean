module

public import ANNS.ChapterI.SmoothFunctionCompleteness
public import Mathlib.Topology.Compactness.SigmaCompact

/-! # Constructed compact covers of finite-dimensional open coordinate domains -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U)

def openCompactCover : CompactCover U := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  exact {
    sets j := Subtype.val '' K j
    compact j := (K.isCompact j).image continuous_subtypeVal
    subset j := by rintro x ⟨y,_,rfl⟩; exact y.property
    covers x hx := by
      obtain ⟨j,hj⟩ := K.exists_mem ⟨x,hx⟩
      exact ⟨j,⟨⟨x,hx⟩,hj,rfl⟩⟩ }

theorem openCompactCover_locally : (openCompactCover hU).CoversLocally := by
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  intro x hx
  obtain ⟨j,hj⟩ := (CompactExhaustion.choice U).exists_mem_nhds ⟨x,hx⟩
  exact ⟨j,hU.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hj⟩

end ANNS.SmoothFunctions
