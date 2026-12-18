module

public import ANNS.ChapterIII.PshRegularization

/-! # ANNS III.2.86. The infimum of suprema over all open neighborhoods. Large neighborhoods can have infinite supremum. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Envelope

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
  {W : Set X} {g h : X → WithBot ℝ} {b : WithBot ℝ} {ι : Type*} {F : ι → X → WithBot ℝ}

theorem open_formula (hg : BoundedAt g x) :
    (↑(reg g x) : WithTop (WithBot ℝ)) =
      ⨅ V : Set X, ⨅ _ : IsOpen V, ⨅ _ : x ∈ V, ⨆ y ∈ V,(↑(g y) : WithTop (WithBot ℝ)) := by
  apply le_antisymm
  · refine le_iInf fun V ↦ le_iInf fun ho ↦ le_iInf fun hx ↦ ?_
    let b := ⨆ y ∈ V,(↑(g y) : WithTop (WithBot ℝ))
    by_cases he : b = ⊤
    · exact le_top.trans_eq he.symm
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp he
    change _ ≤ b
    rw [← ha,WithTop.coe_le_coe]
    apply reg_le
    filter_upwards [ho.mem_nhds hx] with z hz
    apply WithTop.coe_le_coe.mp
    rw [ha]
    exact le_iSup_of_le z (le_iSup_of_le hz le_rfl)
  by_contra! h
  obtain ⟨c,hc,he⟩ := exists_between h
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt he)
  rw [← ha,WithTop.coe_lt_coe] at hc
  rw [← ha] at he
  obtain ⟨b,hb,hg'⟩ := (reg_lt hg).mp hc
  obtain ⟨V,hv,ho,hx⟩ := _root_.mem_nhds_iff.mp hg'
  exact he.not_ge (iInf_le_of_le V (iInf_le_of_le ho (iInf_le_of_le hx
    (iSup_le fun z ↦ iSup_le fun hz ↦ WithTop.coe_le_coe.mpr ((hv hz).trans hb.le)))))

theorem coord (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source) (g : Y → WithBot ℝ) :
    reg (g ∘ e) x = reg g (e x) := by
  rw [reg,reg,← e.map_nhds_eq hx,limsup,limsup,map_map]

end ANNS.ChapterIII.Plurisubharmonic.Envelope
