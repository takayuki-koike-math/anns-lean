module

public import ANNSUedaBridge.HermanGaussPair

/-! # ANNS III.3.11. A quantitative sufficient condition for the Brjuno sum. -/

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
variable {a : ℕ → ℕ} {u : ℕ → ℝ}

def Tempered (θ C : ℝ) := ∀ n : ℕ, alpha θ n * cost θ (n+1) ≤ C

theorem Tempered.shifted (p : Tempered θ C) (h : Irrational θ) (n : ℕ) :
    Tempered (alpha θ n) C := by
  intro i
  rw [cost,shift h,shift h,← Nat.add_assoc]
  exact p (n+i)

theorem Tempered.bound (p : Tempered θ C) (h : Irrational θ) (n : ℕ) :
    term θ (n+1) ≤ beta θ n * C := by
  rw [term,beta_rec h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (p n) (beta_pos h n).le

theorem Tempered.series (p : Tempered θ C) (h : Irrational θ) : Summable (term θ) := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun n => term_nonneg h (n+1)) (p.bound h)
    ((beta_summable h).mul_right C)

theorem Tempered.brjuno (p : Tempered θ C) (h : Irrational θ) : IsBrjuno θ :=
  of_gauss h (p.series h)

theorem Tempered.phi_bound (p : Tempered θ C) (h : Irrational θ) (l : 0 ≤ C) :
    phi θ ≤ cost θ 0 + 4*C := by
  rw [phi,(p.series h).tsum_eq_zero_add,term,beta_zero,one_mul]
  have t := ((summable_nat_add_iff 1).mpr (p.series h)).tsum_le_tsum (p.bound h)
    ((beta_summable h).mul_right C)
  rw [tsum_mul_right] at t
  exact add_le_add le_rfl (t.trans (mul_le_mul_of_nonneg_right (beta_total h) l))

theorem Tempered.all_bounds (p : Tempered θ C) (h : Irrational θ) (l : 0 ≤ C) (n : ℕ) :
    phi (alpha θ n) ≤ cost θ n + 4*C := by
  simpa only [cost,shift h,Nat.add_zero] using (p.shifted h n).phi_bound (irrational h n) l

end Herman
end
end ANNS.ChapterIII.Dynamics
