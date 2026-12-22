module

public import ANNSUedaBridge.FlowExclusion

/-! # ANNS V.3.6. Invariance through a full infinite forward orbit. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
open Real

theorem transverse_pass (hu : ‖S.μ‖ = 1) (ho : Local (ℂ × ℂ) U)
    (hc : S.Controlled U) (h : S.Core U R)
    (hw : ‖w‖ < R) (hn : w ≠ 0) (k : ℕ) : S.Pass U k 0 w := by
  have hR := lt_trans (norm_pos_iff.mpr hn) hw
  by_contra hp
  have he : S.Exit U R k 0 w := ⟨S.row_zero,hn,hw.le,hp⟩
  have hlog := sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr hn) hw)
  obtain ⟨L,hL⟩ := exists_gt (max (0:ℝ) ((S.time k 0 + R^2) / (log R - log ‖w‖)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hL
  have ht : S.score L k 0 w < L * log R - R^2 := by
    unfold score
    linarith [(div_lt_iff₀ hlog).mp h₂,sq_nonneg ‖w‖]
  obtain ⟨m,y,v,he',hf⟩ := S.first_exit hu hR h h₁ ho.1 he
  exact (hf.interior_of_lower he' h he ht).not_ge (hf.exclude he' h hc ho)

theorem stable_of_controlled (hu : ‖S.μ‖ = 1) (ho : Local (ℂ × ℂ) U)
    (hz : S.center ⊆ U) (hc : S.Controlled U) : S.germ.Stable := by
  obtain ⟨R,hR,h⟩ := S.core ho.1 hz
  filter_upwards [ball_mem_nhds (0:ℂ) hR] with w hw
  by_cases hn : w = 0
  · rw [hn]; exact S.germ.trapped_zero
  intro n
  have hq := S.transverse_pass hu ho hc h (by simpa using hw) hn n
  exact (hc (0,S.orbit n w) ⟨S.row_strip S.row_zero,hq.1 n le_rfl⟩ hq.2).1

end Data

end
end ANNS.ChapterIV.Suspension
