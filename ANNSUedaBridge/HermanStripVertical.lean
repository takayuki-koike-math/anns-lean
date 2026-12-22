module

public import ANNSUedaBridge.HermanStripOrbit

/-! # ANNS III.3.11. Borel–Carathéodory bounds independently of the real drift. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}

theorem Traps.near_axis (a : Traps V F r R) (n : ℕ) (x : ℝ) (hz : ‖z‖ ≤ r/2) :
    ‖F^[n] (x+z) - F^[n] x‖ ≤ 2*R := by
  let g := fun w : ℂ => (F^[n] x - F^[n] (x+w)) * I
  have l (w : ℂ) (p : w ∈ ball (0:ℂ) r) : ↑x + w ∈ strip r := by
    change |(↑x+w).im| < r
    rw [add_im,ofReal_im,zero_add]
    exact (abs_im_le_norm w).trans_lt (mem_ball_zero_iff.mp p)
  have d : DifferentiableOn ℂ g (ball 0 r) := by
    intro w p
    exact (analyticAt_const.sub ((a.iterate_hol n _ (l w p)).comp
      (f:=fun y : ℂ => x+y) (analyticAt_const.add analyticAt_id))).mul
        analyticAt_const |>.differentiableAt.differentiableWithinAt
  have u : MapsTo g (ball 0 r) {w | w.re ≤ R} := by
    intro w p
    change (g w).re ≤ R
    simp only [g,mul_I_re,sub_im,a.iterate_im,zero_sub,neg_neg]
    exact (le_abs_self _).trans (show |(F^[n] (↑x+w)).im| < R from a.stay n (l w p)).le
  have b : ‖z‖ < r := by linarith [a.inner]
  have v := borelCaratheodory_zero a.outer d u a.inner (mem_ball_zero_iff.mpr b)
    (by simp [g])
  simp only [g,norm_mul,norm_I,mul_one,norm_sub_rev (F^[n] x)] at v
  apply v.trans
  rw [div_le_iff₀ (sub_pos.mpr b)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [a.outer])

end Herman
end
end ANNS.ChapterIII.Dynamics
