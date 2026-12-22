module

public import ANNSUeda.Suspension.MarkedLoops

/-! # ANNS IV.7. Winding in the marked period lattice, in traversal order. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open ANNS.AlgebraicTopology
open scoped unitInterval

theorem quotient_cover : IsAddQuotientCoveringMap S.base S.base.ker := by
  have h := S.lattice.local_homeomorph
  apply (h.isOpenMap.isQuotientMap h.continuous
    S.lattice.surjective).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
  apply isDiscrete_iff_nhdsWithin.mpr
  intro x hx
  refine le_antisymm ?_ (pure_le_nhdsWithin hx)
  apply le_pure_iff.mpr
  have ht : x ∈ (S.lattice.liftChart x).target := h.self_mem_localInverseAt_target
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((S.lattice.liftChart x).open_target.mem_nhds ht)] with y hy hy'
  apply (S.lattice.liftChart x).symm.injOn hy' ht
  rw [S.lattice.liftChart_symm]
  exact (show S.base y = 0 from hy).trans (show S.base x = 0 from hx).symm

def origin : S.base ⁻¹' ({0} : Set Torus) := ⟨0,map_zero _⟩

def winding : Pi1 Torus 0 ≃* Multiplicative S.base.ker :=
  (S.quotient_cover.fundamentalGroupEquiv S.origin).op.trans
    (MulOpposite.opMulEquiv.symm.trans MulOpposite.opMulEquiv.symm)

theorem winding_marked (hz : S.base z = 0) :
    S.winding (loopClass (S.marked z hz)) = .ofAdd ⟨z,hz⟩ := by
  have he : S.quotient_cover.fundamentalGroupEquiv S.origin
      (.of (.mk (S.marked z hz))) = .op (.ofAdd ⟨z,hz⟩) :=
    S.quotient_cover.fundamentalGroupToMulOpposite_apply_mk_eq
      (Γ := ⟨segment z,segment_continuous z⟩) rfl (segment_start z) (by
        change segment z 1 = z + 0
        simp)
  simp [winding,loopClass,he]

end Data

end
end ANNS.ChapterIV.Suspension
