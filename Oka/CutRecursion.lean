module

public import Oka.CutGrowth
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! One-variable division by z − t. Use the tail of the series for small z and the forward recurrence away from zero. The bound is uniform across the unit circle. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {z : ℂ} {a b : ℕ → ℂ} {C r δ : ℝ}



def Recurs (z : ℂ) (a b : ℕ → ℂ) :=
  z * b 0 = a 0 ∧ ∀ n, z * b (n+1) = a (n+1) + b n

def out (z : ℂ) (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => a 0 / z
  | n+1 => (a (n+1) + out z a n) / z

def tailValue (z : ℂ) (a : ℕ → ℂ) (d : ℕ) :=
  ∑' n, z^n * a (d+n)

def quotient (z : ℂ) (a : ℕ → ℂ) (n : ℕ) :=
  if ‖z‖ < 1 then -tailValue z a (n+1) else out z a n

theorem tail_step {d : ℕ} (h : Summable (fun n => z^n * a (d+n))) :
    tailValue z a d = a d + z * tailValue z a (d+1) := by
  unfold tailValue
  rw [h.tsum_eq_zero_add,← tsum_mul_left]
  simp only [pow_zero,one_mul,add_zero]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ',mul_assoc,show d+(n+1) = d+1+n by omega]

def TailCondition (z : ℂ) (a : ℕ → ℂ) :=
  ‖z‖ < 1 → (HasSum (fun n => z^n * a n) 0 ∧
    ∀ d, Summable (fun n => z^n * a (d+n)))

theorem quotient_recurs (h : TailCondition z a) : Recurs z a (quotient z a) := by
  by_cases hz : ‖z‖ < 1
  · obtain ⟨he,ht⟩ := h hz
    have e : tailValue z a 0 = 0 := by simpa [tailValue] using he.tsum_eq
    rw [tail_step (ht 0)] at e
    simp only [Recurs,quotient,ite_eq_left hz,mul_neg,zero_add]
    refine ⟨by linear_combination -e,fun n => ?_⟩
    rw [tail_step (ht (n+1))]
    ring
  · have hn : z ≠ 0 := fun e => hz (by simp [e])
    simp only [Recurs,quotient,ite_eq_right hz]
    exact ⟨by rw [out,mul_div_cancel₀ _ hn],fun n => by rw [out,mul_div_cancel₀ _ hn]⟩

theorem Recurs.unique_zero (h : Recurs z 0 b) (n : ℕ) : b n = 0 := by
  by_cases e : z = 0
  · simpa [e] using (h.2 n).symm
  induction n with
  | zero => exact (mul_eq_zero.mp h.1).resolve_left e
  | succ m ih => exact (mul_eq_zero.mp (show z * b (m+1) = 0 by
      simpa [ih] using h.2 m)).resolve_left e

theorem Recurs.outside (h : Recurs z a b) (hr : 0 < r) (hd : 0 < δ)
    (hz : r+δ ≤ ‖z‖) (ha : ∀ n : ℕ, r^n * ‖a n‖ ≤ C)
    (n : ℕ) : r^n * ‖b n‖ ≤ C/δ := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,le_div_iff₀ hd,mul_comm]
    have e := ha 0
    rw [pow_zero,one_mul,← h.1,norm_mul] at e
    exact (mul_le_mul_of_nonneg_right (by linarith : δ ≤ ‖z‖) (norm_nonneg _)).trans e
  | succ m ih =>
    apply le_of_mul_le_mul_left _ (add_pos hr hd)
    calc
      _ ≤ ‖z‖ * (r^(m+1) * ‖b (m+1)‖) :=
        mul_le_mul_of_nonneg_right hz (by positivity)
      _ = r^(m+1) * ‖a (m+1) + b m‖ := by rw [← h.2,norm_mul]; ring
      _ ≤ r^(m+1) * (‖a (m+1)‖ + ‖b m‖) := by gcongr; exact norm_add_le _ _
      _ = r^(m+1) * ‖a (m+1)‖ + r * (r^m * ‖b m‖) := by rw [pow_succ]; ring
      _ ≤ C + r * (C/δ) := add_le_add (ha _) (mul_le_mul_of_nonneg_left ih hr.le)
      _ = _ := by field_simp; ring

theorem tail_bound (h : TailCondition z a) (hr : 0 < r) (hd : 0 < δ)
    (hl : r+δ+δ < 1) (hz : ‖z‖ < r+δ) (hc : 0 ≤ C)
    (ha : ∀ n : ℕ, (r+δ+δ)^n * ‖a n‖ ≤ C) (n : ℕ) :
    r^n * ‖quotient z a n‖ ≤ C/δ := by
  let u := r+δ+δ
  have hu : 0 < u := by unfold u; positivity
  have h1 : ‖z‖ < 1 := hz.trans ((lt_add_of_pos_right _ hd).trans hl)
  have q := hasSum_geometric_of_lt_one (div_pos (add_pos hr hd) hu).le
    ((div_lt_one hu).mpr (lt_add_of_pos_right _ hd))
  have e := (h h1).2 (n+1)
  have est : ‖tailValue z a (n+1)‖ ≤ (1-(r+δ)/u)⁻¹ * (C/u^(n+1)) := by
    apply e.hasSum.norm_le_of_bounded (q.mul_right _)
    intro j
    rw [norm_mul,norm_pow]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz.le j)
      (norm_nonneg _)).trans
    have hh : u^(n+1+j) * ‖a (n+1+j)‖ ≤ C := ha _
    rw [pow_add] at hh
    rw [div_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh (pow_nonneg (add_pos hr hd).le j)]
  rw [quotient,ite_eq_left h1,norm_neg]
  apply (mul_le_mul_of_nonneg_left est (pow_nonneg hr.le _)).trans
  have he : 1-(r+δ)/u = δ/u := by field_simp; unfold u; ring
  rw [he,pow_succ]
  field_simp
  have hp : r^n ≤ u^n := pow_le_pow_left₀ hr.le (by unfold u; linarith) _
  nlinarith [mul_le_mul_of_nonneg_right hp hc]

theorem quotient_bound (h : TailCondition z a) (hr : 0 < r) (hd : 0 < δ)
    (hl : r+δ+δ < 1) (hc : 0 ≤ C)
    (ha : ∀ n : ℕ, (r+δ+δ)^n * ‖a n‖ ≤ C) (n : ℕ) :
    r^n * ‖quotient z a n‖ ≤ C/δ := by
  rcases lt_or_ge ‖z‖ (r+δ) with hz|hz
  · exact tail_bound h hr hd hl hz hc ha n
  exact (quotient_recurs h).outside hr hd hz
    (fun i => le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (by linarith) _)
      (norm_nonneg _)) (ha i)) n

end Oka.Grauert.Cut
