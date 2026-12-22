module

public import ANNSUedaBridge.HermanAxisInterval

/-! # ANNS III.3.11. The welded interval obeys the endpoint equation as a germ. -/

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
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem PeriodData.interval_weld (a : PeriodData A d r F J) (i : t ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℝ (axisInterval A J) t ∧ 0 < deriv (axisInterval A J) t := by
  have h := a.interval_bounds i
  have q : -1/25 ≤ t*A := by linarith
  have p : t*A-A ≤ 1/25 := by linarith
  exact a.interval_smooth (a.chart.axis_hol q p) (a.chart.axis_pos q p)

theorem PeriodData.axis_weld (a : PeriodData A d r F J)
    (f : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) :
    Fundamental V (axisInterval A J) := by
  refine ⟨fun _ i => (a.interval_weld i).1,fun _ i => (a.interval_weld i).2,?_⟩
  have q : ∀ᶠ x : ℝ in 𝓝 0, |x*A| < 1/16 :=
    (continuous_id.mul continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds (by norm_num : |id (0:ℝ)*A| < 1/16))
  filter_upwards [q] with x h
  have b : |(↑(x*A):ℂ).im| < d-1 := by rw [ofReal_im,abs_zero];linarith [a.tall]
  have e := a.inner (z:=↑(x*A)) h b
  have w := f (J (↑(x*A):ℂ)).re
  rw [a.chart.real] at w
  rw [axisInterval,axisInterval,add_mul,one_mul,ofReal_add,e,w,ofReal_re]
end Herman
end
end ANNS.ChapterIII.Dynamics
