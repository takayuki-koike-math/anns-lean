module

public import ANNSUedaBridge.AmbientDiskBounds

/-! # ANNS III.3.10. Taylor expansion on the full open parameter disc, including R = ∞. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
theorem le_radius (h : HasFPowerSeriesAt g p 0) (u : AnalyticOnNhd ℂ g (eball 0 R)) :
    R ≤ p.radius := by
  by_contra! e
  obtain ⟨r,t,s,a⟩ := ENNReal.lt_iff_exists_real_btwn.mp e
  let r' : ℝ≥0 := ⟨r,t⟩
  have w : ENNReal.ofReal r = (r':ℝ≥0∞) := by
    change ENNReal.ofReal (r':ℝ) = (r':ℝ≥0∞)
    rw [ENNReal.ofReal_coe_nnreal]
  have v : 0 < r' := ENNReal.coe_pos.mp ((bot_le.trans_lt s).trans_eq w)
  have b : DifferentiableOn ℂ g (closedBall 0 r') := u.differentiableOn.mono (closed_subset a)
  have k := b.hasFPowerSeriesOnBall v
  rw [h.eq_formalMultilinearSeries k.hasFPowerSeriesAt,w] at s
  exact s.not_ge k.r_le

theorem has_series (h : HasFPowerSeriesAt g p 0) (u : AnalyticOnNhd ℂ g (eball 0 R))
    (v : 0 < R) : HasFPowerSeriesOnBall g p 0 R := by
  have w := (p.hasFPowerSeriesOnBall h.radius_pos).mono v (le_radius h u)
  exact w.congr (eqOn w.analyticOnNhd u ((same_germ w.hasFPowerSeriesAt h).mpr rfl))
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
