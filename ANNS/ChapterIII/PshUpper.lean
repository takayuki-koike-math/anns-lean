module

public import ANNS.ChapterIII.PshAffineLines

/-! # ANNS III.2.80. Extended real arithmetic for sums, positive multiples and decreasing limits. -/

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

theorem upper_pair {p q : WithBot ℝ} {d : ℝ} (h : p+q < d) :
    ∃ a b : ℝ, p < a ∧ q < b ∧ a+b < d := by
  cases p with
  | bot =>
    cases q with
    | bot => exact ⟨0,d-1,WithBot.bot_lt_coe _,WithBot.bot_lt_coe _,by linarith⟩
    | coe y => exact ⟨d-y-2,y+1,WithBot.bot_lt_coe _,WithBot.coe_lt_coe.mpr (by linarith),by linarith⟩
  | coe x =>
    cases q with
    | bot => exact ⟨x+1,d-x-2,WithBot.coe_lt_coe.mpr (by linarith),WithBot.bot_lt_coe _,by linarith⟩
    | coe y =>
      rw [← WithBot.coe_add,WithBot.coe_lt_coe] at h
      exact ⟨x+(d-x-y)/3,y+(d-x-y)/3,WithBot.coe_lt_coe.mpr (by linarith),
        WithBot.coe_lt_coe.mpr (by linarith),by linarith⟩

theorem upper_add {X : Type} [TopologicalSpace X] {W : Set X} {u v : X → WithBot ℝ}
    (hu : UpperSemicontinuousOn u W) (hv : UpperSemicontinuousOn v W) :
    UpperSemicontinuousOn (u+v) W := by
  intro z hz d hd
  obtain ⟨d,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hd)
  obtain ⟨a,b,ha,hb,h⟩ := upper_pair (p := u z) (q := v z) hd
  filter_upwards [hu z hz _ ha,hv z hz _ hb] with y hy hy'
  apply (add_le_add hy.le hy'.le).trans_lt
  rw [← WithBot.coe_add]
  exact WithBot.coe_lt_coe.mpr h

def scale (c : ℝ) : WithBot ℝ → WithBot ℝ := WithBot.map (c * ·)

theorem scale_lt {c b : ℝ} (hc : 0 < c) {p : WithBot ℝ} :
    scale c p < b ↔ p < (b / c : ℝ) := by
  cases p with
  | bot => simp [scale]
  | coe x => simp only [scale,WithBot.map_coe,WithBot.coe_lt_coe,lt_div_iff₀ hc,mul_comm c x]

theorem upper_scale {X : Type} [TopologicalSpace X] {W : Set X} {u : X → WithBot ℝ}
    (hu : UpperSemicontinuousOn u W) {c : ℝ} (hc : 0 < c) :
    UpperSemicontinuousOn (scale c ∘ u) W := by
  intro z hz d hd
  obtain ⟨d,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hd)
  exact (hu z hz _ ((scale_lt hc).mp hd)).mono fun _ h ↦ (scale_lt hc).mpr h

end ANNS.ChapterIII.Plurisubharmonic
