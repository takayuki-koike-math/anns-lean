module

public import Oka.HyperAlternating

/-! Weak and strong Morse inequalities, with Euler equality at a gap in the upper sequence. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
variable {a : ℤ} {v h : ℤ → ℕ}

def Morse (a : ℤ) (v h : ℤ → ℕ) : Prop :=
  ∃ t : ℤ → ℕ, (∀ q, q < a → t q = 0) ∧ ∀ q, a ≤ q → v q = h q + t (q-1) + t q

variable (g : Morse a v h)
include g

theorem Morse.weak {n : ℤ} (l : a ≤ n) : h n ≤ v n := by
  obtain ⟨t,_,b⟩ := g
  rw [b n l]
  omega

theorem Morse.strong (n : ℤ) : partialEuler a n h ≤ partialEuler a n v := by
  obtain ⟨t,l,b⟩ := g
  rw [partial_balance a n v h t l b]
  omega

theorem Morse.euler {n : ℤ} (z : v (n+1) = 0) :
    euler a n v = euler a n h := by
  obtain ⟨t,l,b⟩ := g
  have e : t n = 0 := by
    by_cases r : n < a
    · exact l _ r
    have d := b (n+1) (by omega)
    rw [add_sub_cancel_right] at d
    omega
  rw [euler_balance a n v h t l b,e,Nat.cast_zero,mul_zero,add_zero]

theorem Morse.replace {v' h' : ℤ → ℕ}
    (p : ∀ n, a ≤ n → v n = v' n) (q : ∀ n, a ≤ n → h n = h' n) :
    Morse a v' h' := by
  obtain ⟨t,l,b⟩ := g
  refine ⟨t,l,fun n r => ?_⟩
  rw [← p n r,← q n r,b n r]
end Oka.Grauert.Hyper.Numeric
