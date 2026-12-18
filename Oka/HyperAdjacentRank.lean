module

public import Oka.HyperPartialOrder

/-! Telescoping a sequence of rank balances. The two complexes have common lower bound r and their cone starts at r-1. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 102000
variable {r : ℤ} {v h w t : ℤ → ℕ}

theorem adjacent_rank (l : ∀ i < r, h i = 0) (a : ∀ i < r, t i = 0)
    (b : ∀ i, h i + v (i+1) = w i + t i + t (i+1)) (n : ℤ) :
    partialEuler (r-1) (n-1) w + (t n : ℤ) =
      partialEuler r n v + partialEuler r (n-1) h := by
  have z {m : ℤ} (e : m < r) : partialEuler (r-1) (m-1) w + (t m : ℤ) =
      partialEuler r m v + partialEuler r (m-1) h := by
    rw [partial_before _ (show m-1 < r-1 by omega),a m e,partial_before _ e,
      partial_before _ (show m-1 < r by omega)]
    simp
  induction n using Int.inductionOn' (b := r-1) with
  | zero => exact z (by omega)
  | pred i e _ => exact z (by omega)
  | succ i e ih =>
    rw [add_sub_cancel_right]
    have f := partial_sum w e
    have g := partial_next (r := r) (n := i) v (by omega)
    have u : partialEuler r (i-1) h + partialEuler r i h = h i := by
      by_cases x : r ≤ i
      · exact partial_sum h x
      rw [partial_before _ (show i-1 < r by omega),partial_before _ (lt_of_not_ge x),
        l i (lt_of_not_ge x)]
      simp
    have := b i
    omega
end Oka.Grauert.Hyper.Numeric
