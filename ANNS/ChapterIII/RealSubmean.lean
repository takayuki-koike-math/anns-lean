module

public import ANNS.ChapterIII.PshLocalization

/-! # ANNS III.2.81. Removing lower truncations for continuous real-valued functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Plane

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open InnerProductSpace
open scoped Laplacian

variable {U : Set ℂ} {f g : ℂ → ℝ} {x z : ℂ} {r ε : ℝ}

def ofReal {X : Type} (f : X → ℝ) (z : X) : WithBot ℝ := f z

theorem upper_iff {X : Type} [TopologicalSpace X] {Ω : Set X} {f : X → ℝ} :
    UpperSemicontinuousOn (ofReal f) Ω ↔ UpperSemicontinuousOn f Ω := by
  constructor
  · intro h x hx b hb
    exact (h x hx _ (WithBot.coe_lt_coe.mpr hb)).mono fun _ hz ↦ WithBot.coe_lt_coe.mp hz
  intro h x hx b hb
  obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hb)
  exact (h x hx b (WithBot.coe_lt_coe.mp hb)).mono fun _ hz ↦ WithBot.coe_lt_coe.mpr hz

theorem of_mean (ho : IsOpen U) (hf : ContinuousOn f U)
    (hh : ∀ z ∈ U, ∀ᶠ r in 𝓝[>] (0:ℝ), f z ≤ circleAverage f z r) :
    SubharmonicOn (ofReal f) U := by
  have hu : UpperSemicontinuousOn (ofReal f) U := upper_iff.mpr hf.upperSemicontinuousOn
  refine ⟨hu,fun z hz ↦ ?_⟩
  filter_upwards [hh z hz,small_discs (ho.mem_nhds hz)] with r h hr
  intro b
  have hs := sphere_subset_closedBall.trans hr.2
  apply WithBot.coe_le_coe.mpr
  exact h.trans (circleAverage_mono ((hf.mono hs).circleIntegrable hr.1.le)
    (clip_integrable hu hr.1.le hs b) (fun _ _ ↦ WithBot.coe_le_coe.mp (le_clip b (ofReal f) _)))

theorem mean (hf : ContinuousOn f U) (hs : SubharmonicOn (ofReal f) U)
    (hr : 0 < r) (hd : closedBall x r ⊆ U) :
    f x ≤ circleAverage f x r := by
  obtain ⟨b,hb⟩ := (isCompact_closedBall x r).bddBelow_image (hf.mono hd)
  have he : EqOn (clip b (ofReal f)) f (sphere x |r|) := by
    rw [abs_of_pos hr]
    intro z hz
    rw [clip_coe (u := ofReal f) (z := z) (a := f z) rfl]
    exact max_eq_right (hb (mem_image_of_mem _ (sphere_subset_closedBall hz)))
  refine (WithBot.coe_le_coe.mp (le_clip b (ofReal f) x)).trans ?_
  exact (hs.circle hr hd b).trans_eq (circleAverage_congr_sphere he)

end ANNS.ChapterIII.Plurisubharmonic.Plane
