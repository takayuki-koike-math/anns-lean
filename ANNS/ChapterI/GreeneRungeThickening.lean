module

public import ANNS.ChapterI.GreeneRungePaths
public import ANNS.ChapterI.GreeneRungeWindow

/-! # A neighbourhood basis of compact sets without relatively compact holes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    {K L U : Set M} {p : M}

variable [LocallyCompactSpace M] [SigmaCompactSpace M] [PreconnectedSpace M] [NoncompactSpace M]

theorem NoHoles.thicken (hh : NoHoles K) (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ D,IsCompact D ∧ NoHoles D ∧ K ⊆ interior D ∧ D ⊆ U := by
  obtain ⟨B,hb,hk',_⟩ := exists_compact_between hk ho hs
  have hl := fill_compact (CompactExhaustion.choice M) hb
  let P := fun t : Set M ↦ ∃ D : Set M,IsCompact D ∧ K ⊆ interior D ∧ D ⊆ B ∧ t ⊆ (fill D)ᶜ
  have he : P (fill B \ U) := by
    refine IsCompact.induction_on (p := P) (hl.diff ho) ?_ ?_ ?_ ?_
    · exact ⟨B,hb,hk',Subset.rfl,empty_subset _⟩
    · rintro s t hst ⟨D,hd,hi,hb',ht⟩
      exact ⟨D,hd,hi,hb',hst.trans ht⟩
    · rintro s t ⟨D,hd,hi,hb',ht⟩ ⟨E,he,hi',hb'',ht'⟩
      exact ⟨D ∩ E,hd.inter he,by rw [interior_inter]; exact subset_inter hi hi',
        inter_subset_left.trans hb',union_subset
          (ht.trans (compl_subset_compl.mpr (fill_mono inter_subset_left)))
          (ht'.trans (compl_subset_compl.mpr (fill_mono inter_subset_right)))⟩
    · intro p hp
      obtain ⟨S,hc,hpre,hp',ha,hn⟩ := hh.escape hk.isClosed (fun h ↦ hp.2 (hs h)) hl
      obtain ⟨D,hd,hi,hd'⟩ := exists_compact_between hk
        (isOpen_interior.inter hc.isClosed.isOpen_compl)
        (subset_inter hk' (fun _ h h' ↦ ha h' h))
      have hm : D ⊆ B := hd'.trans (inter_subset_left.trans interior_subset)
      have hx : p ∈ (fill D)ᶜ := by
        have hdis : Disjoint S D := disjoint_left.mpr fun _ h h' ↦ (hd' h').2 h
        rcases fill_saturated hpre (Or.inl hdis) with h|h
        · exact disjoint_left.mp h hp'
        · exact (hn (h.trans (fill_mono hm))).elim
      exact ⟨(fill D)ᶜ,mem_nhdsWithin_of_mem_nhds
        ((fill_closed hd.isClosed).isOpen_compl.mem_nhds hx),D,hd,hi,hm,Subset.rfl⟩
  obtain ⟨D,hd,hi,hm,ht⟩ := he
  refine ⟨fill D,fill_compact (CompactExhaustion.choice M) hd,fill_noHoles D,
    hi.trans (interior_mono (subset_fill _)),?_⟩
  intro p hp
  by_contra hn
  exact ht ⟨fill_mono hm hp,hn⟩ hp

end ANNS.GreeneWu
