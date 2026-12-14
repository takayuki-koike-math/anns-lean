module

public import ANNS.ChapterI.UnorientedSideAtlas

/-! # I.8.58. Coorientation is automatic on a simply connected ambient manifold -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

variable {X : Type*} [TopologicalSpace X] {Y : Set X}

theorem SideAtlas.coorientable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (A : SideAtlas Y) : Nonempty (Coorientation Y) := by
  obtain ⟨g,hg⟩ := A.cover.global
  refine ⟨⟨fun _ ↦ g,fun _ ↦ Eventually.of_forall fun _ ↦ EventuallyEq.rfl,?_⟩⟩
  rintro ⟨x,hx⟩ s hs
  obtain ⟨σ,hσ⟩ := hg x
  let T := {z | z ∉ Y → g z=σ (A.label x z)}
  have ht : T ∈ 𝓝 x := hσ
  obtain ⟨W,wo,wx,ws,hW⟩ := A.basis x hx _ (inter_mem hs
    (inter_mem ((A.openU x).mem_nhds (A.mem x)) ht))
  have wu : W ⊆ A.U x := fun _ hz ↦ (ws hz).2.1
  refine ⟨W,wo,wx,ws.trans inter_subset_left,fun b ↦ ?_⟩
  have he : W ∩ side Y g b=W ∩ side Y (A.label x) (σ.symm b) := by
    ext z
    refine and_congr_right fun hz ↦ and_congr_right fun hn ↦ ?_
    rw [(ws hz).2.2 hn,← Equiv.eq_symm_apply]
  rw [he]
  have hb : x ∈ closure (W ∩ side Y (A.label x) (σ.symm b)) := by
    exact mem_closure_iff_nhds.mpr fun s hs ↦ by
      obtain ⟨z,⟨hz,hz'⟩,ht⟩ := A.see_both hx (A.mem x) (σ.symm b) (inter_mem hs (wo.mem_nhds wx))
      exact ⟨z,hz,hz',ht⟩
  refine ⟨?_,⟨A.see_both hx (A.mem x) _ (wo.mem_nhds wx),hW _⟩,hb⟩
  have h := wo.inter (A.sides x (σ.symm b))
  rwa [← inter_assoc,inter_eq_self_of_subset_left wu] at h

end ANNS.Hypersurface
