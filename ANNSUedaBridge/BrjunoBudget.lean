module

public import ANNSUedaBridge.BrjunoScale

/-! # ANNS III.3.12. A monotone bound for the cost at one denominator -/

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


def charge (e : ℕ → ℝ) (q : ℝ) (n : ℕ) : ℝ := if Bad e q n then q else 0

/-- The maximum of the previous values of 4n − 2q, with a surcharge
of q at bad degrees. A nonnegative amount is reserved for every split. -/
def budget (e : ℕ → ℝ) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (budget e q n) (4*((n+1:ℕ):ℝ) - 2*q + charge e q (n+1))

theorem budget_mono (e : ℕ → ℝ) (q : ℝ) : Monotone (budget e q) :=
  monotone_nat_of_le_succ fun n => by rw [budget];exact le_max_left _ _

theorem budget_nonneg (e : ℕ → ℝ) (q : ℝ) (n : ℕ) : 0 ≤ budget e q n :=
  (budget_mono e q) (Nat.zero_le n)

theorem budget_lower (e : ℕ → ℝ) (q : ℝ) (hn : 0 < n) :
    4 * (n:ℝ) - 2*q + charge e q n ≤ budget e q n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [budget]
  exact le_max_right _ _

theorem charge_nonneg (h : 0 < q) (e : ℕ → ℝ) (n : ℕ) : 0 ≤ charge e q n :=
  by unfold charge;split <;> positivity

theorem budget_upper (h : 0 < q) (e : ℕ → ℝ) (hn : 0 < budget e q n) :
    budget e q n ≤ 4*(n:ℝ) - q := by
  induction n with
  | zero => simp [budget] at hn
  | succ n ih =>
    rw [budget] at hn ⊢
    have hc : charge e q (n+1) ≤ q := by unfold charge;split <;> linarith
    have t : 0 ≤ 4*((n+1:ℕ):ℝ) - q := by
      rcases lt_max_iff.mp hn with u|u
      · push_cast
        linarith [ih u]
      linarith
    apply max_le
    · rcases lt_or_ge 0 (budget e q n) with u|u
      · push_cast
        linarith [ih u]
      exact u.trans t
    linarith

end Brjuno

end
end ANNS.ChapterIII.Dynamics
