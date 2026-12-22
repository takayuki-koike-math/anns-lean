module

public import ANNSUedaBridge.HermanSchwarzianIterate

/-! # ANNS III.3.11. From the square-sum to the nonlinearity via an extremum. -/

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
theorem ScaleControl.schwarzian_le (d : ScaleControl V k t E M)
    (p : 0 < K) (b : ∀ x, |schwarzian (V:CircleDeg1Lift) x| ≤ K) (o : j ≤ k) (x : ℝ) :
    |t^2 * schwarzian (V:CircleDeg1Lift)^[j] x| ≤ K * (E^2*M) := by
  rw [scale_schwarzian d.smooth]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (d.squares x o) p.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg (localScale V t x i))]
  exact mul_le_mul_of_nonneg_right (b _) (sq_nonneg _)

theorem nonlinearity_iterate_period (V : CircleDeg1Liftˣ) (j : ℕ) :
    Periodic (nonlinearity (V:CircleDeg1Lift)^[j]) 1 := by
  rw [← coe_pow,← Units.val_pow_eq_pow_val]
  exact nonlinearity_period _

theorem ScaleControl.bend_sq (d : ScaleControl V k t E M)
    (p : 0 < K) (b : ∀ x, |schwarzian (V:CircleDeg1Lift) x| ≤ K) (o : j ≤ k) (x : ℝ) :
    (bend V j t x)^2 ≤ 2*K*(E^2*M) := by
  have c : Continuous (nonlinearity (V:CircleDeg1Lift)^[j]) :=
    continuous_iff_continuousAt.mpr fun x => ((d.smooth.iterate j).reg x).continuousAt
  obtain ⟨y,e,l⟩ := critical_dominates (nonlinearity_iterate_period V j) c x
  have a := (abs_le.mp (d.schwarzian_le p b o y)).1
  rw [schwarzian,e] at a
  rw [bend,mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (sq_le_sq.mpr l) (sq_nonneg _))
  linarith only [a]
end Herman
end
end ANNS.ChapterIII.Dynamics
