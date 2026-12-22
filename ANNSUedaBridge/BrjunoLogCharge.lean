module

public import ANNSUedaBridge.BrjunoReturns

/-! # ANNS III.3.12. Paying the logarithm of one small divisor at the first sufficient return -/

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


variable {Q : ℕ → ℝ}


def cost (e Q : ℕ → ℝ) (N n : ℕ) :=
  ∑ i ∈ Finset.range N, weight Q i * charge e (Q i) n

def reserve (e Q : ℕ → ℝ) (N n : ℕ) :=
  ∑ i ∈ Finset.range N, weight Q i * budget e (Q i) n

theorem Returns.term (h : Returns e Q) (i n : ℕ) : 0 ≤ weight Q i * charge e (Q i) n :=
  mul_nonneg (h.weight_nonneg i) (charge_nonneg (h.pos i) e n)

theorem Returns.log_bound (h : Returns e Q) (hn : 2 ≤ n) (w : 2*(n:ℝ) ≤ Q N) :
    -Real.log (e (n-1)) ≤ cost e Q N n := by
  have a : ∃ i : ℕ, 1 / Q i ≤ e (n-1) := ⟨N,h.threshold hn w⟩
  have u := Nat.find_spec a
  have v : Nat.find a ≤ N := Nat.find_min' a (h.threshold hn w)
  have j : -Real.log (e (n-1)) ≤ Real.log (Q (Nat.find a)) := by
    have t := Real.log_le_log (one_div_pos.mpr (h.pos _)) u
    rw [one_div,Real.log_inv] at t
    linarith
  refine j.trans ?_
  obtain hi|⟨i,hi⟩ := (Nat.find a).eq_zero_or_pos.imp_right fun t =>
    Nat.exists_eq_succ_of_ne_zero t.ne'
  · rw [hi,h.start,Real.log_one]
    exact Finset.sum_nonneg fun i _ => h.term i n
  have bad : Bad e (Q i) n := ⟨hn,lt_of_not_ge (Nat.find_min a (by omega : i < Nat.find a))⟩
  have eqn : weight Q i * charge e (Q i) n = Real.log (Q (Nat.find a)) := by
    rw [hi,charge,ite_eq_left bad,weight,div_mul_cancel₀ _ (h.pos i).ne']
  rw [← eqn]
  exact Finset.single_le_sum (f:=fun j => weight Q j * charge e (Q j) n) (fun k _ => h.term k n)
    (Finset.mem_range.mpr (by omega : i < N))

end Brjuno

end
end ANNS.ChapterIII.Dynamics
