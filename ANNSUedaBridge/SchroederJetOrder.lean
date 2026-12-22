module

public import ANNSUedaBridge.SchroederJetPolynomial

/-! # ANNS IV.8.11. Analytic order versus the Taylor jet in (318) -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n : ℕ} {p q : Series} {l a : ℂ} {f g : ℂ → ℂ}
open FormalMultilinearSeries

/-- Big O at the origin, including its value at the origin. -/
def Order (n : ℕ) (f : ℂ → ℂ) : Prop :=
  f =O[𝓝 (0 : ℂ)] fun z => z^n

theorem taylor (hf : HasFPowerSeriesAt f p 0) (n : ℕ) :
    Order n (fun z => f z - p.partialSum n z) := by
  apply IsBigO.of_norm_right
  simpa only [zero_add, norm_pow] using hf.isBigO_sub_partialSum_pow n

theorem Order.sub (hf : Order n f) (hg : Order n g) :
    Order n (fun z => f z - g z) := IsBigO.sub hf hg

theorem Order.lower (hf : Order (n+1) f) : Order n f :=
  IsBigO.trans hf (isLittleO_pow_pow (Nat.lt_succ_self n)).isBigO

theorem monomial_zero (h : Order (n+1) (fun z => a * z^n)) : a = 0 := by
  by_contra he
  have hv : (fun z : ℂ => z^n) =o[𝓝 0] fun z => z^n :=
    (isLittleO_const_mul_left_iff he).mp
      (IsBigO.trans_isLittleO h (isLittleO_pow_pow (Nat.lt_succ_self n)))
  have hz : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  have hn : ∃ᶠ z : ℂ in 𝓝 0, z^n ≠ 0 :=
    (hz.mono fun _ t => pow_ne_zero n t).frequently.filter_mono (show 𝓝[≠] 0 ≤ 𝓝 (0 : ℂ) from inf_le_left)
  exact isLittleO_irrefl hn hv

theorem leading_unique (ha : Order (n+1) (fun z => f z - a * z^n))
    {b : ℂ} (hb : Order (n+1) (fun z => f z - b * z^n)) : a = b := by
  apply sub_eq_zero.mp
  apply monomial_zero (n := n)
  simpa only [sub_sub_sub_cancel_left, sub_mul] using hb.sub ha

theorem partial_zero (v : ∀ i < n, p.coeff i = 0) (z : ℂ) :
    p.partialSum n z = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [eval_coeff, v i (Finset.mem_range.mp hi), zero_mul]

theorem leading (hf : HasFPowerSeriesAt f p 0) (h : ∀ i < n, p.coeff i = 0) :
    Order (n+1) (fun z => f z - p.coeff n * z^n) := by
  have e (z : ℂ) : p.partialSum (n+1) z = p.coeff n * z^n := by
    rw [partialSum, Finset.sum_range_succ, eval_coeff]
    exact add_eq_right.mpr (partial_zero h z)
  simpa only [e] using taylor hf (n+1)

theorem order_iff (hf : HasFPowerSeriesAt f p 0) :
    Order n f ↔ ∀ i < n, p.coeff i = 0 := by
  constructor
  · induction n with
    | zero => exact fun _ i hi => absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro h i hi
      have ht := ih h.lower
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with t | rfl
      · exact ht i t
      · exact leading_unique (leading hf ht) (b := 0)
          (by simpa only [zero_mul, sub_zero] using h)
  · intro h
    simpa only [partial_zero h, sub_zero] using taylor hf n

/-- Equal jets are exactly equality modulo the indicated power. -/
theorem jet_eq_iff (hf : HasFPowerSeriesAt f p 0) (hg : HasFPowerSeriesAt g q 0) :
    jet n p = jet n q ↔ Order n (fun z => f z - g z) := by
  change jet n p = jet n q ↔ Order n (f - g)
  rw [order_iff (hf.sub hg)]
  change _ ↔ ∀ i < n, p.coeff i - q.coeff i = 0
  refine ⟨fun e i hi => sub_eq_zero.mpr (congrFun e ⟨i,hi⟩), ?_⟩
  exact fun h => funext fun j => sub_eq_zero.mp (h j j.isLt)

end ANNS.ChapterIV.Conjugacy
