module

public import ANNSUedaBridge.HermanStripRational

/-! # ANNS III.3.11. Finite analytic averaging gives a genuine coordinate even at rational rotation number. -/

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
variable {f : ℝ → ℝ} {U : CircleDeg1Lift}

theorem power_axis (p : AnalyticOnNhd ℝ U univ) (n : ℕ) :
    AnalyticOnNhd ℝ (U^n:CircleDeg1Lift) univ := by
  induction n with
  | zero => exact fun _ _ => analyticAt_id
  | succ n ih =>
    rw [pow_succ']
    exact fun x _ => (p _ (mem_univ _)).comp (ih x (mem_univ _))

def finiteSum (U : CircleDeg1Lift) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range n, ((U^k) x - (U^k) 0)

theorem finite_analytic (p : AnalyticOnNhd ℝ U univ) (n : ℕ) :
    AnalyticOnNhd ℝ (finiteSum U n) univ := by
  induction n with
  | zero =>
    unfold finiteSum
    simp only [Finset.range_zero,Finset.sum_empty]
    exact analyticOnNhd_const
  | succ n ih =>
    unfold finiteSum
    simp only [Finset.sum_range_succ]
    exact fun x u => (ih x u).add ((power_axis p n x u).sub analyticAt_const)

theorem finite_pos (p : AnalyticOnNhd ℝ U univ) (hn : 0 < n) (x : ℝ) :
    0 < deriv (finiteSum U n) x := by
  let g := fun y => finiteSum U n y - y
  have m : Monotone g := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    intro s t h
    simp only [g,finiteSum,Finset.sum_range_succ',pow_zero,CircleDeg1Lift.coe_one,id_eq,sub_zero,add_sub_cancel_right]
    exact Finset.sum_le_sum fun k _ => sub_le_sub_right ((U^(k+1)).monotone h) _
  have z : 0 ≤ deriv g x := m.deriv_nonneg
  rw [show deriv g x = deriv (finiteSum U n) x - 1 from
    ((finite_analytic p n x (mem_univ _)).differentiableAt.hasDerivAt.sub (hasDerivAt_id' x)).deriv] at z
  linarith

end Herman
end
end ANNS.ChapterIII.Dynamics
