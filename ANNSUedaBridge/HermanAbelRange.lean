module

public import ANNSUedaBridge.HermanAbelMatch

/-! # ANNS III.3.11. The real inverse is in the enlarged fundamental interval. -/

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
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}

theorem PeriodChart.re_bounds (a : PeriodChart V F B r) (x : ℝ) :
    |(B x).re - x| ≤ 1/10000 := by
  have t := (abs_re_le_norm _).trans (a.near x)
  rwa [sub_re,ofReal_re] at t

theorem Compatible.back_inside (c : Compatible V B A) (a : PeriodChart V F B r)
    (p : 0 < firstLength V) (h : x ∈ shortInterval) :
    A (firstLength V*x) ∈ longInterval := by
  constructor
  · rw [← A.symm.le_iff_le,A.symm_apply_apply,
      c.match_axis (show (-1/25:ℝ) ∈ longInterval from ⟨le_rfl,by norm_num⟩),realChart]
    exact mul_le_mul_of_nonneg_left (by
      linarith [(abs_le.mp (a.re_bounds (-1/25))).2,h.1]) p.le
  rw [← A.symm.le_iff_le,A.symm_apply_apply,
    c.match_axis (show (1+1/25:ℝ) ∈ longInterval from ⟨by norm_num,le_rfl⟩),realChart]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (a.re_bounds (1+1/25))).1,h.2]) p.le

theorem Compatible.match_at (c : Compatible V B A) (a : PeriodChart V F B r)
    (l : x ∈ longInterval) :
    (A.symm x:ℂ) = (firstLength V:ℂ) * B x := by
  rw [c.match_axis l,a.real_value l]

end Herman
end
end ANNS.ChapterIII.Dynamics
