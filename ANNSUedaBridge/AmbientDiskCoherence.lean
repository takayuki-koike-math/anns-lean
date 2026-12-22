module

public import ANNSUedaBridge.AmbientDiskEquation

/-! # ANNS III.3.10. A single Taylor sum represents every normalized chart. -/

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
theorem Chart.agrees (w : Chart f μ U h R) (a : Ambient f μ U)
    (l : Linearizing f μ g) (t : HasFPowerSeriesAt g p 0) : EqOn h p.sum (eball 0 R) := by
  have b := w.series a l t
  have v := (p.hasFPowerSeriesOnBall t.radius_pos).mono w.pos b.r_le
  exact eqOn w.hol v.analyticOnNhd ((same_germ b.hasFPowerSeriesAt v.hasFPowerSeriesAt).mpr rfl)

theorem Chart.canonical (w : Chart f μ U h R) (a : Ambient f μ U)
    (l : Linearizing f μ g) (t : HasFPowerSeriesAt g p 0) :
    Chart f μ U p.sum R := by
  have b := w.series a l t
  have v := (p.hasFPowerSeriesOnBall t.radius_pos).mono w.pos b.r_le
  have e := w.agrees a l t
  obtain ⟨q,d⟩ := a.hol _ a.origin
  have j := (analytic_iff d a.zero a.first b.hasFPowerSeriesAt).mp w.linear
  exact ⟨w.pos,(analytic_iff d a.zero a.first v.hasFPowerSeriesAt).mpr j,v.analyticOnNhd,
    fun _ k => e k ▸ w.maps k⟩
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
