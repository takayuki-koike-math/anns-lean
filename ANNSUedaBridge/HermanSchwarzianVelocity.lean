module

public import ANNSUedaBridge.HermanSchwarzianVariation

/-! # ANNS III.3.11. Relative variation of the first derivatives over two minimal lengths. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
variable {f g : ℝ → ℝ} {K : ℝ}
theorem FlatOrbit.velocity_near (d : FlatOrbit V k t E u) (l : j ≤ k)
    (r : u ≤ 1/2) (h : |a-b| ≤ 2*t) :
    |velocity V j a - velocity V j b| ≤ 4*u*velocity V j b := by
  have p := d.smooth.velocity_pos j a
  have q := d.smooth.velocity_pos j b
  have w : |Real.log (velocity V j a) - Real.log (velocity V j b)| ≤ 2*u := by
    apply (d.log_bound l _ _).trans
    apply (mul_le_mul_of_nonneg_left h (div_pos d.small d.pos).le).trans_eq
    rw [mul_left_comm,div_mul_cancel₀ _ d.pos.ne']
  have i := (Real.abs_exp_sub_one_le (w.trans (by linarith))).trans (mul_le_mul_of_nonneg_left w
    (by norm_num))
  rw [Real.exp_sub,Real.exp_log p,Real.exp_log q,div_sub_one q.ne',abs_div,
    abs_of_pos q,div_le_iff₀ q] at i
  linarith only [i]

theorem lap_deriv (s : SmoothPair V) (θ : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (lap V θ n:CircleDeg1Lift) (velocity V (delay θ n) x) x := by
  rw [show ⇑(lap V θ n:CircleDeg1Lift) = fun z =>
    (V:CircleDeg1Lift)^[delay θ n] z - turns θ n from funext (iterateShift_apply V _ _)]
  exact (((s.iterate _).diff x).hasDerivAt).sub_const _
end Herman
end
end ANNS.ChapterIII.Dynamics
