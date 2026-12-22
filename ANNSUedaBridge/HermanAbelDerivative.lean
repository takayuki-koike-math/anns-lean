module

public import ANNSUedaBridge.HermanAbelChart

/-! # ANNS III.3.11. Positivity of the derivative of the real restriction from the uniform chart bound. -/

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

theorem PeriodChart.real_reg (a : PeriodChart V F B r) (p : 1 ≤ r)
    (h : x ∈ longInterval) : AnalyticAt ℂ B x := by
  apply a.hol <;> simp only [ofReal_re,ofReal_im,abs_zero] <;> linarith [h.1,h.2]

theorem PeriodChart.axis_deriv (a : PeriodChart V F B r) (p : 1 ≤ r)
    (h : x ∈ longInterval) : 0 < deriv (fun t : ℝ => (B t).re) x := by
  have b := a.buffer (z:=x) (by rwa [ofReal_re]) (by simp only [ofReal_im,abs_zero];linarith)
  have d := b.deriv_bound (mem_closedBall_self (by norm_num))
  have j := (a.real_reg p h).differentiableAt.hasDerivAt
  rw [show deriv (fun v => B v-v) (x:ℂ) = deriv B x - 1 from (j.sub (hasDerivAt_id' _)).deriv] at d
  have v := (abs_le.mp ((abs_re_le_norm _).trans d)).1
  rw [sub_re,one_re] at v
  rw [j.real_of_complex.deriv]
  linarith

theorem PeriodChart.real_hol (a : PeriodChart V F B r) (p : 1 ≤ r) :
    AnalyticOnNhd ℝ (realChart V B) longInterval :=
  fun _ h => analyticAt_const.mul (a.real_reg p h).re_ofReal

theorem PeriodChart.real_pos (a : PeriodChart V F B r) (p : 1 ≤ r)
    (d : 0 < firstLength V) (h : x ∈ longInterval) : 0 < deriv (realChart V B) x := by
  have j := ((a.real_reg p h).re_ofReal.differentiableAt.hasDerivAt).const_mul (firstLength V)
  unfold realChart
  rw [j.deriv]
  exact mul_pos d (a.axis_deriv p h)

end Herman
end
end ANNS.ChapterIII.Dynamics
