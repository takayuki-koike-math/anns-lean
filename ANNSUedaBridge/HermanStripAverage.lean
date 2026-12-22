module

public import ANNSUedaBridge.HermanStripNormal

/-! # ANNS III.3.11. Averages on the real axis and the exact telescoping formula. -/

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

def realMean (L : CircleDeg1Lift) (n : ℕ) (x : ℝ) :=
  (∑ k ∈ Finset.range n, ((L^k) x - (L^k) 0)) / (n : ℝ)

theorem Traps.mean_axis (a : Traps V F r R) (n : ℕ) (x : ℝ) :
    cesaro F n x = (realMean (V:CircleDeg1Lift) n x : ℂ) := by
  simp only [cesaro,a.center_axis,realMean,ofReal_div,ofReal_sum,ofReal_natCast]

theorem mean_monotone (L : CircleDeg1Lift) (n : ℕ) : Monotone (realMean L n) := by
  intro x y h
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ => sub_le_sub_right ((L^k).monotone h) _) (by positivity)

theorem mean_zero (L : CircleDeg1Lift) (n : ℕ) : realMean L n 0 = 0 := by
  simp [realMean]

theorem mean_period (L : CircleDeg1Lift) (hn : 0 < n) (x : ℝ) :
    realMean L n (x+1) = realMean L n x + 1 := by
  have j (k : ℕ) : (L^k) (x+1) - (L^k) 0 = ((L^k) x - (L^k) 0) + 1 := by
    rw [map_add_one]
    ring
  simp only [realMean,j,Finset.sum_add_distrib,Finset.sum_const, Finset.card_range,
    nsmul_eq_mul,mul_one,add_div,div_self (by positivity : (n:ℝ) ≠ 0)]

theorem mean_change (L : CircleDeg1Lift) (n : ℕ) (x : ℝ) :
    realMean L n (L x) - realMean L n x = ((L^n) x - x)/n := by
  unfold realMean
  rw [← sub_div,← Finset.sum_sub_distrib]
  simp only [sub_sub_sub_cancel_right,← CircleDeg1Lift.mul_apply,← pow_succ]
  rw [Finset.sum_range_sub (fun k => (L^k) x)]
  rfl

end Herman
end
end ANNS.ChapterIII.Dynamics
