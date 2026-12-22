module

public import ANNSUedaBridge.BrjunoBudget

/-! # ANNS III.3.12. The gain at a split including the one-sided case -/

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


theorem Scale.earlier (h : Scale e q) (u : Bad e q n) (hk : k < n) :
    budget e q k ≤ 4*(n:ℝ) - 2*q := by
  induction k with
  | zero =>
    rw [budget]
    linarith [h.large u]
  | succ k ih =>
    rw [budget]
    apply max_le (ih (by omega))
    unfold charge
    split
    · next hv => linarith [h.separated u hv hk,h.pos]
    · linarith [show ((k+1:ℕ):ℝ) < n by exact_mod_cast hk]

theorem budget_linear (h : 0 < q) (e : ℕ → ℝ) (n : ℕ) : budget e q n ≤ 4*(n:ℝ) := by
  rcases lt_or_ge 0 (budget e q n) with u|u
  · linarith [budget_upper h e u]
  exact u.trans (by positivity)

theorem Scale.one_side (h : Scale e q) (hk : k < n) :
    charge e q n + budget e q k ≤ budget e q n := by
  by_cases u : Bad e q n
  · linarith [h.earlier u hk,budget_lower e q (by omega : 0 < n)]
  rw [charge,ite_eq_right u,zero_add]
  exact budget_mono e q hk.le

theorem Scale.split (h : Scale e q) (hi : 0 < i) (hj : 0 < j) :
    charge e q (i+j) + (budget e q i + budget e q j) ≤ budget e q (i+j) := by
  rcases lt_or_ge 0 (budget e q i) with u|u
  · rcases lt_or_ge 0 (budget e q j) with w|w
    · have t := budget_lower e q (by omega : 0 < i + j)
      push_cast at t
      linarith [budget_upper h.pos e u,budget_upper h.pos e w]
    linarith [h.one_side (show i < i+j by omega)]
  linarith [h.one_side (show j < i+j by omega)]

end Brjuno

end
end ANNS.ChapterIII.Dynamics
