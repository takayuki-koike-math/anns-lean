module

public import ANNSUedaBridge.GermArithmetic

/-! # ANNS IV.6.10. Vanishing and the frame convention. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext
variable {Y : Type} [TopologicalSpace Y]
    {E B : Y → Type} [∀ p, AddCommGroup (E p)] [∀ p, AddCommGroup (B p)]
    {I J K : Type}

namespace Cycle
variable {P : Coeff E} {Q : Coeff B} {U : I → Opens Y} {V : J → Opens Y}
    (c : Cycle P U)

theorem zero_iff_glues : c.cohomology = 0 ↔
    ∃ b : ∀ i,P.group (U i), ∀ i j p (hi : p ∈ U i) (hj : p ∈ U j),
      (b i).val ⟨p,hi⟩ = c.val i j p hi hj + (b j).val ⟨p,hj⟩ := by
  rw [zero_iff]
  constructor
  · rintro ⟨b,h⟩
    refine ⟨fun i => -(b i),fun i j p hi hj => ?_⟩
    change -(b i).val ⟨p,hi⟩ = c.val i j p hi hj + -(b j).val ⟨p,hj⟩
    rw [h]
    abel
  rintro ⟨b,h⟩
  refine ⟨fun i => -(b i),fun i j p hi hj => ?_⟩
  change c.val i j p hi hj = -(b j).val ⟨p,hj⟩ - -(b i).val ⟨p,hi⟩
  rw [neg_sub_neg,h i j p hi hj,add_sub_cancel_right]

end Cycle

end
end ANNS.ChapterIV.GermCohomology
