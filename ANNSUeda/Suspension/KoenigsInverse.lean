module

public import ANNSUeda.Suspension.ContractingLimit

/-! # ANNS IV.7. III.3.10(i). The repelling case by inversion, and both directions of conjugacy. -/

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

namespace Koenigs

open Metric
variable {f : ℂ → ℂ} {d z : ℂ}

/-- A normalized solution of the Schröder equation. -/
def Schroeder (f : ℂ → ℂ) (d : ℂ) (g : Germ) : Prop :=
  g.multiplier = 1 ∧ ∀ᶠ w in 𝓝 (0:ℂ), g.e (f w) = d * g.e w

/-- The direction of the coordinate in (251). -/
structure Linearizing (f : ℂ → ℂ) (d : ℂ) (h : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ h 0
  zero : h 0 = 0
  first : deriv h 0 = 1
  equation : ∀ᶠ w in 𝓝 (0:ℂ), f (h w) = h (d*w)

theorem inverse_derivative (b : Germ) : deriv b.e.symm 0 = b.multiplier⁻¹ := by
  apply (b.e.hasDerivAt_symm b.target b.nonzero _).deriv
  rw [b.symm_zero]
  exact (b.regular _ b.zero).differentiableAt.hasDerivAt

theorem attracting (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hd : deriv f 0 = d)
    (hn : d ≠ 0) (hs : ‖d‖ < 1) : ∃ b, Schroeder f d b := by
  obtain ⟨D⟩ := disc ha h0 hd hn hs
  obtain ⟨b,hb⟩ := Germ.represents D.analytic D.at_zero (D.first.trans_ne one_ne_zero)
  refine ⟨b,?_,?_⟩
  · rw [Germ.multiplier,hb,D.first]
  · rw [hb]
    filter_upwards [ball_mem_nhds (0:ℂ) D.radius] with w hw using D.conjugacy hw

theorem hyperbolic (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hd : deriv f 0 = d)
    (hn : d ≠ 0) (hs : ‖d‖ ≠ 1) : ∃ b, Schroeder f d b := by
  rcases lt_or_gt_of_ne hs with h | h
  · exact attracting ha h0 hd hn h
  obtain ⟨a,rfl⟩ := Germ.represents ha h0 (hd.trans_ne hn)
  have he : deriv a.e.symm 0 = d⁻¹ :=
    (inverse_derivative a).trans (congrArg Inv.inv hd)
  have hi : ‖d⁻¹‖ < 1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ h
  obtain ⟨b,hb,e⟩ := attracting (a.inverse _ a.target) a.symm_zero he (inv_ne_zero hn) hi
  have t : Tendsto a.e (𝓝 0) (𝓝 0) := by simpa only [a.fixed] using ha.continuousAt.tendsto
  refine ⟨b,hb,?_⟩
  filter_upwards [t.eventually e,a.e.open_source.mem_nhds a.zero] with w hw hw'
  rw [a.e.left_inv hw'] at hw
  rw [hw,mul_inv_cancel_left₀ hn]

theorem Schroeder.inverse {b : Germ} (s : Schroeder f d b) (ha : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) : Linearizing f d b.e.symm := by
  have t : Tendsto b.e.symm (𝓝 0) (𝓝 0) := by
    simpa only [b.symm_zero] using (b.e.symm.continuousAt b.target).tendsto
  have v : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [h0] using ha.continuousAt.tendsto
  refine ⟨b.inverse _ b.target,b.symm_zero,by rw [inverse_derivative,s.1,inv_one],?_⟩
  filter_upwards [t.eventually s.2,b.e.open_target.mem_nhds b.target,
    t (v (b.e.open_source.mem_nhds b.zero))] with w hw hm hk
  rw [b.e.right_inv hm] at hw
  rw [← hw,b.e.left_inv hk]

end Koenigs

end
end ANNS.ChapterIV.Suspension
