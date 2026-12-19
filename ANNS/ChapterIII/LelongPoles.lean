module

public import ANNS.ChapterIII.LelongHomogeneity

/-! # ANNS III.2.102. A positive Lelong number forces value minus infinity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open Real
variable [NormedSpace ℂ E] [Nontrivial E]

theorem center_bound (h : Valid u x) (hle : ∀ᶠ y in 𝓝[≠] x,u y ≤ (M : WithBot ℝ)) :
    u x ≤ (M : WithBot ℝ) := by
  obtain ⟨D,ho,hx,hu,_⟩ := h
  obtain ⟨w,hw⟩ := exists_ne (0:E)
  have ht := (line_punctured x hw).eventually hle
  have ht' := eventually_nhdsWithin_iff.mp ht
  have hs : line x w ⁻¹' D ∈ 𝓝 (0:ℂ) :=
    (line_cont x w).continuousAt (ho.mem_nhds (by rwa [line_zero]))
  obtain ⟨r,hr,hR⟩ := (small_discs (inter_mem hs ht')).exists
  have hh := hu.disk x w hw r hr (fun _ hz ↦ (hR hz).1) M
  refine hh.trans_eq (congrArg (fun a : ℝ ↦ (a : WithBot ℝ)) ?_)
  refine Eq.trans (circleAverage_congr_sphere (f₂ := fun _ ↦ M) ?_) (circleAverage_const _ _ _)
  rw [abs_of_pos hr]
  intro z hz
  have hn : z ≠ 0 := norm_pos_iff.mp (by rwa [show ‖z‖ = r by simpa using mem_sphere_iff_norm.mp hz])
  exact le_antisymm (clip_le_iff.mpr ⟨le_rfl,(hR (sphere_subset_closedBall hz)).2 hn⟩)
    (floor_le _ _ _)

theorem pole (h : Valid u x) (hp : 0 < number u x) : u x = ⊥ := by
  by_contra hn
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hn
  have he : u x ≤ (↑(a-1) : WithBot ℝ) := by
    apply center_bound h
    filter_upwards [h.attained.strict hp (a-1)] with y hy
    simpa only [zero_mul,zero_add] using hy.le
  rw [← ha,WithBot.coe_le_coe] at he
  linarith

theorem zero_at_finite (h : Valid u x) (hf : u x ≠ ⊥) : number u x = 0 :=
  le_antisymm (le_of_not_gt (fun hp ↦ hf (pole h hp))) h.nonneg

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
