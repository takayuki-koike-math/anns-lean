module

public import ANNSUedaBridge.BrjunoYoccoz
public import ANNSUedaBridge.BrjunoDiophantine

/-! # ANNS III.3.11. The classical Gauss sum and the convergent-denominator definition (255). -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}

/-- Classical Brjuno function on its convergence set. -/
def phi (θ : ℝ) : ℝ := ∑' n, term θ n
def cost (θ : ℝ) (i : ℕ) := Real.log (alpha θ i)⁻¹

theorem irrational (h : Irrational θ) (n : ℕ) : Irrational (alpha θ n) :=
  (tail_irr h n).sub_intCast _

theorem shift (h : Irrational θ) (n i : ℕ) : alpha (alpha θ n) i = alpha θ (n+i) := by
  induction i with
  | zero =>
    rw [Nat.add_zero,alpha_zero,Int.fract_eq_self.mpr ⟨(alpha_pos h n).le,alpha_lt _ _⟩]
  | succ i ih =>
    rw [alpha_succ,ih,← Nat.add_assoc,← alpha_succ]

theorem cost_pos (h : Irrational θ) (n : ℕ) : 0 < cost θ n :=
  Real.log_pos (inv_large θ h n)


theorem cost_upper (h : Irrational θ) (n : ℕ) :
    cost θ n ≤ Real.log 2 + Real.log (denoms θ (n+1)) := by
  have p := (total_bounds h (n+1)).2
  have q := (den_one θ n).trans (total_bounds h n).1
  have l := zero_lt_one.trans (inv_large θ h n)
  rw [total_rec h] at p
  have a := Real.log_le_log l ((le_mul_of_one_le_right l.le q).trans p)
  rwa [Real.log_mul two_ne_zero (den_pos _ _).ne'] at a

theorem direct (h : Irrational θ) (b : IsBrjuno θ) : Summable (term θ) := by
  have hb := (isBrjuno_iff _).mp b
  unfold Condition at hb
  refine Summable.of_nonneg_of_le (term_nonneg h) ?_ (((beta_summable h).mul_right (Real.log 2)).add hb)
  intro n
  change beta θ n * cost θ n ≤ beta θ n * Real.log 2 + Real.log (denoms θ (n+1)) / denoms θ n
  apply (mul_le_mul_of_nonneg_left (cost_upper h n) (beta_pos h n).le).trans
  rw [mul_add,div_eq_inv_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (inv_anti₀ (den_pos θ n) (total_bounds h n).1) (Real.log_nonneg (den_one _ _)))

theorem series_iff (h : Irrational θ) : Summable (term θ) ↔ IsBrjuno θ :=
  ⟨of_gauss h,direct h⟩

theorem beta_shift (h : Irrational θ) (n i : ℕ) :
    beta θ (n+i) = beta θ n * beta (alpha θ n) i := by
  induction i with
  | zero => rw [Nat.add_zero,beta_zero,mul_one]
  | succ i ih =>
    rw [← Nat.add_assoc,beta_rec h,ih,beta_rec (irrational h n),shift h,mul_assoc]

theorem term_shift (h : Irrational θ) (n i : ℕ) :
    term θ (n+i) = beta θ n * term (alpha θ n) i := by
  rw [term,term,beta_shift h,shift h,mul_assoc]

end Herman
end
end ANNS.ChapterIII.Dynamics
