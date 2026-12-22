module

public import ANNSUedaBridge.HermanAbelGerm

/-! # ANNS III.3.11. Analyticity and strict derivative positivity of integer iterates. -/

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

def SmoothPair (V : CircleDeg1Liftˣ) : Prop :=
  AnalyticOnNhd ℝ (V:CircleDeg1Lift) univ ∧ AnalyticOnNhd ℝ (↑V⁻¹:CircleDeg1Lift) univ

theorem SmoothPair.inv (u : SmoothPair V) : SmoothPair V⁻¹ :=
  ⟨u.2,by rw [inv_inv]; exact u.1⟩

theorem SmoothPair.nat (u : SmoothPair V) (k : ℕ) :
    AnalyticOnNhd ℝ (↑(V^k):CircleDeg1Lift) univ := by
  rw [Units.val_pow_eq_pow_val]
  exact power_axis u.1 k

theorem SmoothPair.int (u : SmoothPair V) (n : ℤ) :
    AnalyticOnNhd ℝ (↑(V^n):CircleDeg1Lift) univ := by
  rcases n with k | k
  · rw [Int.ofNat_eq_natCast,zpow_natCast]
    exact u.nat k
  rw [zpow_negSucc,← inv_pow]
  exact u.inv.nat _

theorem SmoothPair.power (u : SmoothPair V) (n : ℤ) : SmoothPair (V^n) := by
  refine ⟨u.int n,?_⟩
  rw [← zpow_neg]
  exact u.int _

theorem SmoothPair.pos (u : SmoothPair V) (x : ℝ) : 0 < deriv (V:CircleDeg1Lift) x := by
  refine lt_of_le_of_ne (V:CircleDeg1Lift).monotone.deriv_nonneg ?_
  intro l
  have h := deriv_comp x (u.2 _ (mem_univ _)).differentiableAt
    (u.1 _ (mem_univ _)).differentiableAt
  rw [show (↑V⁻¹:CircleDeg1Lift) ∘ (V:CircleDeg1Lift) = id from funext (units_inv_apply_apply V),
    deriv_id,l.symm,mul_zero] at h
  exact one_ne_zero h

end Herman
end
end ANNS.ChapterIII.Dynamics
