module

public import Oka.HilbertSamuelCanonical
public import Mathlib.Algebra.Group.ForwardDiff

/-! Iterated forward differences preserve eventual integrality. A negative uniform bound propagates downwards. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}
variable {b c : ℕ → ℕ} {P Q : Polynomial ℚ} {f : ℚ → ℚ} {t : ℚ}

def diff (k : ℕ) (f : ℚ → ℚ) : ℚ → ℚ := (fwdDiff 1)^[k] f

theorem diff_next (k : ℕ) (f : ℚ → ℚ) (n : ℕ) :
    diff (k+1) f n = diff k f (↑(n+1 : ℕ)) - diff k f n := by
  simp only [diff,Function.iterate_succ_apply',fwdDiff,Nat.cast_add,Nat.cast_one]

theorem diff_top (P : Polynomial ℚ) (x : ℚ) :
    diff P.natDegree P.eval x = P.leadingCoeff * (P.natDegree.factorial : ℚ) := by
  rw [diff,Polynomial.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,Pi.natCast_apply,
    smul_eq_mul]

theorem diff_integral (h : Law b P) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, diff k P.eval n = (z : ℚ) := by
  induction k with
  | zero =>
    filter_upwards [h] with n e
    exact ⟨↑(b n),e.trans (Int.cast_natCast _).symm⟩
  | succ k ih =>
    obtain ⟨N,l⟩ := eventually_atTop.1 ih
    filter_upwards [eventually_ge_atTop N] with n e
    obtain ⟨u,t⟩ := l n e
    obtain ⟨v,w⟩ := l (n+1) (Nat.le_succ_of_le e)
    exact ⟨v-u,by rw [diff_next,w,t,Int.cast_sub]⟩

theorem decline (j : t < 0)
    (h : ∀ᶠ n : ℕ in atTop, f (↑(n+1 : ℕ)) - f n ≤ t) :
    ∀ᶠ n : ℕ in atTop, f n ≤ t := by
  obtain ⟨N,l⟩ := eventually_atTop.1 h
  have u (k : ℕ) : f (↑(N+k : ℕ)) ≤ f N + (k : ℚ) * t := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := l (N+k) (Nat.le_add_right _ _)
      rw [← add_assoc,Nat.cast_succ k]
      linarith
  obtain ⟨m,e⟩ := exists_nat_gt ((f N - t) / -t)
  have v := (div_lt_iff₀ (neg_pos.mpr j)).mp e
  filter_upwards [eventually_ge_atTop (N+m)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have w : (m : ℚ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
  linarith [u k,mul_le_mul_of_nonpos_right w j.le]

theorem diff_decline (j : t < 0) (k : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, diff k f n ≤ t) :
    ∀ᶠ n : ℕ in atTop, f n ≤ t := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    apply decline j
    filter_upwards [h] with n e
    rwa [← diff_next]
end Oka.Grauert.HilbertSamuel
