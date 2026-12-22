module

public import ANNSUedaBridge.FinitePanels

/-! # ANNS IV.2.27. Small panels subordinate to any cover of a neighborhood of C. -/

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

open scoped Manifold ContDiff
open Functions
variable {X : Type} [TopologicalSpace X] {C : Set X}

namespace Panels


variable [ChartedSpace (ℂ × ℂ) X]

theorem subordinate (hc : IsCompact C) {J : Type} (U : J → Opens X)
    (hu : C ⊆ (iSup U : Opens X)) :
    ∃ D : Panels C,∃ r : Fin D.size → J,∀ i,D.patch i ≤ U (r i) := by
  classical
  choose j hj using fun p : C => Opens.mem_iSup.mp (hu p.property)
  let V (p : C) : Opens X :=
    ⟨(chartAt (ℂ × ℂ) p.val).source,(chartAt (ℂ × ℂ) p.val).open_source⟩
  let W (p : C) := V p ⊓ U (j p)
  have hw : C ⊆ ⋃ p : C,(W p : Set X) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_chart_source _ _,hj ⟨x,hx⟩⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover _ (fun p => (W p).isOpen) hw
  let e := (Fintype.equivFin t).symm
  have hV (p : C) : SecondCountableTopology ↥(V p) :=
    (chartAt (ℂ × ℂ) p.val).isOpenEmbedding_restrict.isEmbedding.secondCountableTopology
  have hW (p : C) : SecondCountableTopology ↥(W p) :=
    countable_sub inf_le_left (hV p)
  have ha (x : X) (h : x ∈ C) : ∃ i,x ∈ W (e i).val := by
    obtain ⟨p,hp⟩ := mem_iUnion.mp (ht h)
    obtain ⟨a,hx⟩ := mem_iUnion.mp hp
    exact ⟨e.symm ⟨p,a⟩,by rw [e.apply_symm_apply]; exact hx⟩
  exact ⟨⟨_,fun i => W (e i).val,fun i => hW _,ha⟩,fun i => j (e i).val,fun _ => inf_le_right⟩

end Panels

end
end ANNS.ChapterIV.JetTopology
