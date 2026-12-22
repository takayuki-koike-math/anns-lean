module

public import ANNSUedaBridge.SumBlocks

/-! # ANNS IV.1.28. Homeomorphisms with finite partial sums and strict final topology. -/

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

open DirectSum
namespace Sequence
variable (A : Sequence)

open scoped Sequence

def blockIso (n : ℕ) : A.Block n ≃L[ℂ] A.partialSpace n where
  toFun x := ⟨A.expand n x,A.expand_mem x⟩
  invFun y := fun i => A.coord i.val y.val
  map_add' x y := Subtype.ext (map_add (A.expand n) x y)
  map_smul' c x := Subtype.ext (map_smul (A.expand n) c x)
  left_inv x := funext fun i => A.expand_value x i
  right_inv y := by
    apply Subtype.ext
    apply A.coord_ext
    intro i
    by_cases h : i < n
    · exact A.expand_value (fun j : Fin n => A.coord j.val y.val) ⟨i,h⟩
    exact (A.expand_mem (fun j : Fin n => A.coord j.val y.val) i (le_of_not_gt h)).trans
      (y.property i (le_of_not_gt h)).symm
  continuous_toFun := (A.expand n).continuous.subtype_mk _
  continuous_invFun := continuous_pi fun i => (A.continuous_coord i.val).comp continuous_subtypeVal

/-- Chapter I formulates the final property over the real scalars. -/
abbrev piece (n : ℕ) := (A.partialSpace n).restrictScalars ℝ

theorem single_piece (i : ℕ) :
    Continuous (fun x => (⟨A.single i x,A.single_mem i x⟩ : A.piece (i+1))) :=
  (A.continuous_single i).subtype_mk _

theorem isFinal : ANNS.StrictLF.IsFinal A.piece := by
  intro t hg hs hl hc
  apply (ANNS.LocallyConvexFinal.topologicalSpace_le_iff A.injReal).mpr
  apply iSup_le
  intro i
  apply continuous_iff_coinduced_le.mp
  exact @Continuous.comp _ _ _ _ (TopologicalSpace.induced Subtype.val
    (ANNS.LocallyConvexFinal.topologicalSpace A.injReal)) t _ _ (hc (i+1)) (A.single_piece i)

end Sequence

end
end ANNS.ChapterIV.JetTopology
