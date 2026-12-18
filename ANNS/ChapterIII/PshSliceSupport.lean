module

public import ANNS.ChapterIII.PshLocalization

/-! # ANNS III.2.92. A plurisubharmonic minorant touching along each line gives the local submean inequalities. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Set E} {f g : E → WithBot ℝ} {x a v : E} {z : ℂ} {r : ℝ} {n : ℕ}

theorem of_slice_support (ho : IsOpen U) (hu : UpperSemicontinuousOn f U)
    (hs : ∀ x ∈ U, ∀ v : E, v ≠ 0 →
      ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ ∃ g, Psh V g ∧ g x = f x ∧
        ∀ w : ℂ, line x v w ∈ V → g (line x v w) ≤ f (line x v w)) : Psh U f := by
  refine ⟨hu,fun a v hv ↦ ?_⟩
  have hi : UpperSemicontinuousOn (f ∘ line a v) (line a v ⁻¹' U) :=
    hu.comp (line_cont a v).continuousOn (fun _ h ↦ h)
  refine ⟨hi,fun z hz ↦ ?_⟩
  obtain ⟨D,hd,hx,g,hg,he,hl⟩ := hs _ hz v hv
  have hz' : z ∈ line a v ⁻¹' D := hx
  filter_upwards [small_discs ((ho.preimage (line_cont a v)).mem_nhds hz),
    small_discs ((hd.preimage (line_cont a v)).mem_nhds hz')] with r hr hD
  intro b
  rw [Function.comp_apply,← he]
  refine ((le_clip b (g ∘ line a v) z).trans
    (WithBot.coe_le_coe.mpr ((hg.slice a v hv).circle hr.1 hD.2 b))).trans ?_
  apply WithBot.coe_le_coe.mpr
  have h₁ := clip_integrable (hg.slice a v hv).upper hr.1.le
    (sphere_subset_closedBall.trans hD.2) b
  have h₂ := clip_integrable hi hr.1.le (sphere_subset_closedBall.trans hr.2) b
  apply circleAverage_mono h₁ h₂
  rw [abs_of_pos hr.1]
  intro w hw
  have he' : line a v w = line (line a v z) v (w-z) := by
    rw [← line_add,add_sub_cancel]
  apply Slice.clip_order
  change g (line a v w) ≤ f (line a v w)
  rw [he']
  exact hl _ (by rw [← he'];exact hD.2 (sphere_subset_closedBall hw))

end ANNS.ChapterIII.Plurisubharmonic
