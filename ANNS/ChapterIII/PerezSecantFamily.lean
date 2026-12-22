module

public import ANNS.ChapterIII.PerezSecantScale

/-! # ANNS v1.2, III.3.27. Nonvanishing along the compactified dilation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open ExteriorHolomorphic

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}

def clip (u : ℝ) := max 0 (min 1 u)

theorem clip_mem (u : ℝ) : clip u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_zero : clip 0 = 0 := by simp [clip]
theorem clip_one : clip 1 = 1 := by simp [clip]

theorem scale_continuous (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    {z : ℝ → ℂ} (hc : Continuous z) (hz : ∀ t, 1 < ‖z t‖) :
    Continuous (fun p : ℝ × ℝ ↦ scaleAt h (clip p.1) (z p.2)) := by
  have hz' : Continuous (fun p : ℝ × ℝ ↦ z p.2) := hc.comp continuous_snd
  have hu : Continuous (fun p : ℝ × ℝ ↦ (clip p.1 : ℂ)) := by unfold clip; fun_prop
  have ht := hu.div hz' (fun p ↦ norm_pos_iff.mp (zero_lt_one.trans (hz p.2)))
  exact hz'.mul ((hh.regularPart_unit hk).1.continuousOn.comp_continuous ht
    (fun p ↦ reciprocal_mem (clip_mem p.1) (hz p.2)))

theorem scale_ne (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {a b : ℂ}
    (ha : 1 < ‖a‖) (hb : 1 < ‖b‖) (ne : a ≠ b) :
    scaleAt h u a ≠ scaleAt h u b := by
  by_cases e : u = 0
  · rw [e,scaleAt_zero,scaleAt_zero]
    have hc := (hh.regularPart_unit hk).2 0 (mem_ball_self zero_lt_one)
    exact fun eq ↦ ne (mul_right_cancel₀ hc eq)
  rw [scaleAt_eq h e ha,scaleAt_eq h e hb]
  have eu := Complex.ofReal_ne_zero.mpr e
  intro he
  have hx := h.injOn (exterior_ratio hh.toExterior hu e ha)
    (exterior_ratio hh.toExterior hu e hb) (mul_left_cancel₀ eu he)
  exact ne ((div_left_inj₀ eu).mp hx)

end ANNS.ChapterIII.Dynamics.Perez.Periodic
