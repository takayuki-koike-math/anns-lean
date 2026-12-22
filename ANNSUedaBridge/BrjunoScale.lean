module

public import ANNSUedaBridge.SchroederComparison

/-! # ANNS III.3.12. Small divisors at one continued-fraction scale -/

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

namespace Brjuno
open SiegelMajorant
variable {e : ℕ → ℝ} {q r : ℝ} {k n m i j N : ℕ}


/-- The weak separation needed below only concerns the first half
of a return interval. No optimality of the approximant is required. -/
structure Scale (e : ℕ → ℝ) (q : ℝ) : Prop where
  pos : 0 < q
  sub : ∀ p k : ℕ, k < p → 0 < k → e (p-k) ≤ e p + e k
  small : ∀ j : ℕ, 0 < j → 2 * (j:ℝ) ≤ q → 2 / q ≤ e j

/-- n is a degree, so the divisor that occurs at a vertex of size n
is e(n-1). There is no cost at a leaf. -/
def Bad (e : ℕ → ℝ) (q : ℝ) (n : ℕ) : Prop := 2 ≤ n ∧ e (n-1) < 1/q

theorem Scale.large (h : Scale e q) (u : Bad e q n) : q < 2 * (n:ℝ) := by
  have b := u.1
  by_contra! hm
  have t := h.small (n-1) (by omega) (by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one];linarith)
  exact (not_lt_of_ge (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) h.pos.le))
    (t.trans_lt u.2)

theorem Scale.separated (h : Scale e q) (u : Bad e q n)
    (v : Bad e q k) (a : k < n) : q < 2 * ((n:ℝ) - k) := by
  have w := v.1
  have t := h.sub (n-1) (k-1) (by omega) (by omega)
  rw [show n-1-(k-1) = n-k by omega] at t
  by_contra! hl
  have o := h.small (n-k) (by omega) (by rwa [Nat.cast_sub a.le])
  have r := (o.trans t).trans_lt (add_lt_add u.2 v.2)
  rw [← add_div,one_add_one_eq_two] at r
  exact lt_irrefl _ r

end Brjuno

end
end ANNS.ChapterIII.Dynamics
