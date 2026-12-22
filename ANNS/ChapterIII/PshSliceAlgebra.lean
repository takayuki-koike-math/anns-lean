module

public import ANNS.ChapterIII.PshClipAlgebra

/-! # ANNS III.2.80. Closure of the one-variable submean condition, without assuming a finite value. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Slice

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {U V : Set ℂ} {u v : ℂ → WithBot ℝ} {z : ℂ} {r b : ℝ}

theorem of_disk (ho : IsOpen U) (hu : UpperSemicontinuousOn u U)
    (hm : ∀ z ∈ U, ∀ r : ℝ, 0 < r → closedBall z r ⊆ U → ∀ b : ℝ,
      u z ≤ (↑(circleAverage (clip b u) z r) : WithBot ℝ)) : SubharmonicOn u U := by
  refine ⟨hu,fun z hz ↦ ?_⟩
  filter_upwards [small_discs (ho.mem_nhds hz)] with r h using hm z hz _ h.1 h.2

theorem sum_circle (hu : SubharmonicOn u U) (hv : SubharmonicOn v U) (hr : 0 < r)
    (hs : closedBall z r ⊆ U) (b : ℝ) :
    (u+v) z ≤ (↑(circleAverage (clip b (u+v)) z r) : WithBot ℝ) := by
  have hK := sphere_subset_closedBall.trans hs
  obtain ⟨M,hM⟩ := bounded_on (isCompact_sphere z r) ((hu.upper.sup hv.upper).mono hK)
  let d := min M (b-M)
  have hi := clip_integrable hu.upper hr.le hK d
  have hj := clip_integrable hv.upper hr.le hK d
  have hk := clip_integrable (upper_add hu.upper hv.upper) hr.le hK b
  have ha := hu.circle hr hs d
  have hb := hv.circle hr hs d
  refine (add_le_add (le_clip d u z) (le_clip d v z)).trans ?_
  rw [← WithBot.coe_add,WithBot.coe_le_coe]
  refine (add_le_add ha hb).trans ?_
  rw [← circleAverage_add hi hj]
  apply circleAverage_mono (hi.add hj) hk
  rw [abs_of_pos hr]
  intro x hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hM x hx)
  exact clip_add (min_le_left _ _) (le_sub_iff_add_le.mp (min_le_right _ _)) h₁ h₂

theorem sum (ho : IsOpen U) (hu : SubharmonicOn u U) (hv : SubharmonicOn v U) :
    SubharmonicOn (u+v) U :=
  of_disk ho (upper_add hu.upper hv.upper) (fun _ _ _ hr hs ↦ sum_circle hu hv hr hs)

theorem max_pair (ho : IsOpen U) (hu : SubharmonicOn u U) (hv : SubharmonicOn v U) :
    SubharmonicOn (u ⊔ v) U := by
  apply of_disk ho (hu.upper.sup hv.upper)
  intro z _ r hr hs b
  have hK := sphere_subset_closedBall.trans hs
  have hi := clip_integrable (u := u ⊔ v) (hu.upper.sup hv.upper) hr.le hK b
  apply sup_le
  · exact (le_clip b u z).trans (WithBot.coe_le_coe.mpr ((hu.circle hr hs b).trans
      (circleAverage_mono (clip_integrable hu.upper hr.le hK b) hi
        (fun _ _ ↦ clip_order le_sup_left))))
  exact (le_clip b v z).trans (WithBot.coe_le_coe.mpr ((hv.circle hr hs b).trans
    (circleAverage_mono (clip_integrable hv.upper hr.le hK b) hi
      (fun _ _ ↦ clip_order le_sup_right))))

theorem positive (ho : IsOpen U) (hu : SubharmonicOn u U) {c : ℝ} (hc : 0 < c) :
    SubharmonicOn (scale c ∘ u) U := by
  apply of_disk ho (upper_scale hu.upper hc)
  intro z _ r hr hs b
  apply (le_clip b (scale c ∘ u) z).trans
  rw [WithBot.coe_le_coe,clip_scale hc,circleAverage_smul,Pi.smul_apply]
  exact mul_le_mul_of_nonneg_left (hu.circle hr hs (b/c)) hc.le

end ANNS.ChapterIII.Plurisubharmonic.Slice
