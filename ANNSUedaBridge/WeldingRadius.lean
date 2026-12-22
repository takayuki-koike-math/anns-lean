module

public import ANNSUedaBridge.WeldingDisk
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # ANNS III.3.11. A larger radius from a boundary welding. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

theorem radius_gt (p : AnalyticOnNhd ℂ f inside) {q : Schroeder.Series}
    (h : HasFPowerSeriesAt f q 0) : 1 < q.radius := by
  rw [inside_ball] at p
  obtain ⟨r,hr,t⟩ := (isCompact_closedBall 0 1).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ f) (show closedBall 0 1 ⊆ {x | AnalyticAt ℂ f x} from p)
  rw [cthickening_closedBall hr.le zero_le_one] at t
  let R : NNReal := ⟨r+1,by positivity⟩
  have hr' : 1 < R := show (1:ℝ) < r+1 by linarith
  have d : DifferentiableOn ℂ f (closedBall 0 R) :=
    fun x hx => (show AnalyticAt ℂ f x from t hx).differentiableAt.differentiableWithinAt
  have v := d.hasFPowerSeriesOnBall (zero_lt_one.trans hr')
  rw [h.eq_formalMultilinearSeries v.hasFPowerSeriesAt]
  exact lt_of_lt_of_le (by exact_mod_cast hr' : 1 < (R:ENNReal)) v.r_le

/-- Radius is measured after identifying the parameter disk with the unit disk. -/
def Maximal (f : ℂ → ℂ) : Prop :=
  ∃ p : Schroeder.Series, HasFPowerSeriesAt f p 0 ∧ p.radius = 1

theorem Maximal.no_welding (h : Maximal f) (p : DifferentiableOn ℂ f inside)
    (q : Outer g) (v : EqOn f g rim) : False := by
  obtain ⟨a,t,ha⟩ := h
  have m : inside ∈ 𝓝 (0:ℂ) := by rw [inside_ball]; exact closedBall_mem_nhds _ zero_lt_one
  have e : f =ᶠ[𝓝 0] weld f g := (Eventually.mono m fun _ z => (weld_left _ _ z).symm)
  exact (radius_gt (continuation p q v) (t.congr e)).ne ha.symm

end Welding
end
end ANNS.ChapterIII.Dynamics
