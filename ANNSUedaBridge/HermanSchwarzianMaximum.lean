module

public import ANNSUedaBridge.HermanSchwarzianPeriod

/-! # ANNS III.3.11. A critical value dominates the nonlinearity at any point. -/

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
theorem periodic_max (h : Periodic f 1) (c : Continuous f) : ∃ y, ∀ x, f x ≤ f y := by
  obtain ⟨y,l⟩ := min_turn (fun x => -f x) (fun x => congrArg Neg.neg (h x)) c.neg
  exact ⟨y,fun x => neg_le_neg_iff.mp (l x)⟩

theorem critical_dominates (h : Periodic f 1) (c : Continuous f) (x : ℝ) :
    ∃ y, deriv f y = 0 ∧ |f x| ≤ |f y| := by
  rcases le_total 0 (f x) with l|l
  · obtain ⟨y,v⟩ := periodic_max h c
    have a : IsLocalMax f y := Eventually.of_forall v
    exact ⟨y,a.deriv_eq_zero,by rw [abs_of_nonneg l]; exact (v x).trans (le_abs_self _)⟩
  obtain ⟨y,v⟩ := min_turn f h c
  have a : IsLocalMin f y := Eventually.of_forall v
  exact ⟨y,a.deriv_eq_zero,by rw [abs_of_nonpos l]; exact (neg_le_neg (v x)).trans (neg_le_abs _)⟩

theorem SmoothPair.schwarzian_bound (s : SmoothPair V) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, |schwarzian (V:CircleDeg1Lift) x| ≤ K := by
  have c : Continuous (schwarzian (V:CircleDeg1Lift)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have a := s.positiveAnalytic.reg x
    exact (a.deriv.sub ((a.pow 2).div analyticAt_const (by norm_num : (2:ℝ) ≠ 0))).continuousAt
  obtain ⟨y,h⟩ := periodic_max (f:=fun x => |schwarzian (V:CircleDeg1Lift) x|)
    (fun x => congrArg abs (schwarzian_period V x)) c.abs
  exact ⟨|schwarzian (V:CircleDeg1Lift) y| + 1,by positivity,fun x => by linarith [h x]⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
