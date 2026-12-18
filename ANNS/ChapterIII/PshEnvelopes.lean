module

public import ANNS.ChapterIII.MovingDiskLimit

/-! # ANNS III.2.86. The regularized supremum satisfies the disk inequality on every finite dimensional domain. -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
  {a v : E} {z : ℂ} {r δ : ℝ} {u : E → WithBot ℝ} {G : ι → E → WithBot ℝ}

open Mollifier

variable [ProperSpace E] [Nonempty ι]

theorem peak_bound (hb : LocallyBounded U G) (hg : ∀ i, Psh U (G i))
    (hv : v ≠ 0) (hr : 0 < r) (hs : Fits U a v r δ) (hδ : 0 < δ) (b : ℝ) :
    envelope G a ≤ (↑(circleAverage (clip b (movingMax (envelope G) a v δ)) 0 r) : WithBot ℝ) := by
  have hu (x) (hx : x ∈ U) : UpperSemicontinuousAt (envelope G) x := upper_at (hb.sup hx)
  apply reg_le
  filter_upwards [closedBall_mem_nhds a hδ] with y hy
  apply ciSup_le
  intro i
  apply ((hg i).disk y v hv r hr (hs y hy) b).trans
  rw [WithBot.coe_le_coe]
  have hK : sphere 0 r ⊆ line y v ⁻¹' U := sphere_subset_closedBall.trans (hs y hy)
  apply circleAverage_mono (clip_integrable ((hg i).slice y v hv).upper hr.le hK b)
    (clip_integrable (moving_upper hu hs hδ.le) hr.le sphere_subset_closedBall b)
  rw [abs_of_pos hr]
  intro z hz
  obtain ⟨_,_,_,hm⟩ := moving_attain hu hs hδ.le (sphere_subset_closedBall hz)
  exact Slice.clip_order ((hb.le (hs y hy (sphere_subset_closedBall hz)) i).trans (hm y hy))

theorem submean (ho : IsOpen U) (hb : LocallyBounded U G) (hg : ∀ i,Psh U (G i)) :
    DiskMean U (envelope G) := by
  intro a v hv r hr hs b
  obtain ⟨δ,hδ,hfit⟩ := fit ho hs
  have hl := moving_limit (u := envelope G) (fun _ hx ↦ upper_at (hb.sup hx)) hfit hδ hr b
  by_cases he : envelope G a = ⊥
  · rw [he]
    exact bot_le
  obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp he
  rw [← hc,WithBot.coe_le_coe]
  apply ge_of_tendsto hl
  exact Eventually.of_forall fun j ↦ WithBot.coe_le_coe.mp
    (hc.trans_le (peak_bound hb hg hv hr (hfit.mono (radius_le hδ.le j)) (radius_pos hδ j) b))

theorem proposition_2_86 (ho : IsOpen U) (hb : LocallyBounded U G) (hg : ∀ i,Psh U (G i)) :
    Psh U (envelope G) :=
  (disk_iff ho).mpr ⟨hb.upper,submean ho hb hg⟩

end ANNS.ChapterIII.Plurisubharmonic.Envelope
