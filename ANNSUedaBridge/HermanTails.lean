module

public import ANNSUedaBridge.HermanGauss

/-! # ANNS III.3.11. Tail identities and the functional equation for the Brjuno function. -/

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

theorem shifted_sum (h : Irrational θ) (b : IsBrjuno θ) (n : ℕ) :
    Summable (term (alpha θ n)) := by
  have t : Summable (fun i => term θ (i+n)) := (summable_nat_add_iff n).mpr (direct h b)
  apply (t.mul_left (beta θ n)⁻¹).congr
  intro i
  rw [Nat.add_comm,term_shift h,inv_mul_cancel_left₀ (beta_pos h n).ne']

theorem brjuno_shift (h : Irrational θ) (b : IsBrjuno θ) (n : ℕ) :
    IsBrjuno (alpha θ n) :=
  of_gauss (irrational h n) (shifted_sum h b n)

theorem sum_shift (h : Irrational θ) (n : ℕ) :
    ∑' i, term θ (i+n) = beta θ n * phi (alpha θ n) := by
  rw [phi,← tsum_mul_left]
  exact tsum_congr (fun i => by rw [Nat.add_comm,term_shift h])

theorem phi_zero (h : Irrational θ) : phi (alpha θ 0) = phi θ := by
  simpa only [Nat.add_zero,beta_zero,one_mul,phi] using (sum_shift h 0).symm

theorem phi_eq (h : Irrational θ) (b : IsBrjuno θ) :
    phi θ = cost θ 0 + alpha θ 0 * phi (alpha θ 1) := by
  have t := (direct h b).tsum_eq_zero_add
  rw [sum_shift h,term,beta_rec h,beta_zero,one_mul,one_mul] at t
  exact t

theorem phi_succ (h : Irrational θ) (b : IsBrjuno θ) (i : ℕ) :
    phi (alpha θ i) = cost θ i + alpha θ i * phi (alpha θ (i+1)) := by
  simpa only [cost,shift h,Nat.add_zero] using phi_eq (irrational h i) (brjuno_shift h b i)

theorem phi_nonneg (h : Irrational θ) : 0 ≤ phi θ := tsum_nonneg (term_nonneg h)

theorem cost_le (h : Irrational θ) (b : IsBrjuno θ) (i : ℕ) :
    cost θ i ≤ phi (alpha θ i) := by
  rw [phi_succ h b]
  exact le_add_of_nonneg_right (mul_nonneg (alpha_pos h _).le (phi_nonneg (irrational h _)))

end Herman
end
end ANNS.ChapterIII.Dynamics
