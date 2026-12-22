module

public import ANNS.ChapterIII.CircleSemiconjugacy

/-! # Continued fractions for circle dynamics (ANNS III.3.1)

Indices start at zero. The zeroth state contains both the convergent 0/1
and its predecessor 1/0. In particular the first two denominators may agree.
-/

@[expose] public section

open Filter Topology

namespace ANNS.ChapterIII.Dynamics.Convergents

noncomputable section

structure State where
  r : ℝ
  p0 : ℤ
  q0 : ℕ
  p : ℤ
  q : ℕ

def step (s : State) : State :=
  let a := ⌊s.r⁻¹⌋
  ⟨Int.fract s.r⁻¹, s.p, s.q, a * s.p + s.p0, a.toNat * s.q + s.q0⟩

def cf (θ : ℝ) : ℕ → State
  | 0 => ⟨θ, 1, 0, 0, 1⟩
  | n + 1 => step (cf θ n)

def num (θ : ℝ) (n : ℕ) := (cf θ n).p
def den (θ : ℝ) (n : ℕ) := (cf θ n).q
def err (θ : ℝ) (n : ℕ) : ℝ := den θ n * θ - num θ n

variable {θ : ℝ}

theorem remainder (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    Irrational (cf θ n).r ∧ (cf θ n).r ∈ Set.Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨hθ, h⟩
  | succ n ih =>
    let r := (cf θ n).r
    have hir : Irrational (Int.fract r⁻¹) := ih.1.inv.sub_intCast _
    exact ⟨hir, lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hir.ne_zero),
      Int.fract_lt_one _⟩

theorem digit_pos (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    1 ≤ ⌊(cf θ n).r⁻¹⌋ := by
  obtain ⟨_,ha,hb⟩ := remainder hθ h n
  rw [Int.le_floor, Int.cast_one]
  exact (one_lt_inv₀ ha).mpr hb |>.le

theorem den_step (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    den θ n + (cf θ n).q0 ≤ den θ (n + 1) := by
  have ha : 1 ≤ ⌊(cf θ n).r⁻¹⌋.toNat := by have := digit_pos hθ h n; omega
  unfold den
  simp only [cf, step]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ ha) _

theorem den_pos (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    0 < den θ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => have := den_step hθ h n; omega

theorem den_lt (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) : den θ n < den θ (n+1) := by
  cases n with
  | zero => omega
  | succ n =>
    have hi : 0 < (cf θ (n+1)).q0 := den_pos hθ h n
    have := den_step hθ h (n+1)
    omega

theorem den_tendsto (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (den θ) atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun n => ?_) tendsto_id
  change n ≤ den θ n
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 1 ≤ n
    · exact le_trans (Nat.succ_le_succ ih) (den_lt hθ h hn)
    · have : n = 0 := by omega
      subst n
      exact den_pos hθ h 1

theorem recurrence (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (den θ (n+1) : ℤ) = ⌊(cf θ n).r⁻¹⌋ * den θ n + (cf θ n).q0 := by
  simp only [den, cf, step, Nat.cast_add, Nat.cast_mul,
    Int.toNat_of_nonneg (show 0 ≤ ⌊(cf θ n).r⁻¹⌋ from le_trans (by decide) (digit_pos hθ h n))]

theorem determinant (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    num θ (n+1) * den θ n - num θ n * den θ (n+1) = (-1 : ℤ)^n := by
  rw [recurrence hθ h, show num θ (n+1) = ⌊(cf θ n).r⁻¹⌋ * num θ n + (cf θ n).p0 from rfl]
  induction n with
  | zero =>
    change (_ * 0 + 1) * 1 - 0 * (_ * 1 + 0) = (-1 : ℤ) ^ 0
    ring
  | succ n ih =>
    rw [show (cf θ (n+1)).p0 = num θ n from rfl, show (cf θ (n+1)).q0 = den θ n from rfl,
      recurrence hθ h, show num θ (n+1) = ⌊(cf θ n).r⁻¹⌋ * num θ n + (cf θ n).p0 from rfl,
      pow_succ, ← ih]
    ring

theorem bezout (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    IsCoprime (num θ n) (den θ n : ℤ) := by
  let d : ℤ := (-1)^n
  have hd : d*d = 1 := by simp [d, ← mul_pow]
  have hd' : num θ (n+1) * den θ n - num θ n * den θ (n+1) = d := determinant hθ h n
  refine ⟨-d * den θ (n+1), d * num θ (n+1), ?_⟩
  linear_combination d * hd' + hd

theorem error_ratio (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    err θ (n+1) = -(cf θ (n+1)).r * err θ n := by
  have go (k : ℕ) (hk : (cf θ k).q0 * θ - (cf θ k).p0 = -err θ k / (cf θ k).r) :
      err θ (k+1) = -(cf θ (k+1)).r * err θ k := by
    have hq : (den θ (k+1) : ℝ) =
        (⌊(cf θ k).r⁻¹⌋ : ℝ) * den θ k + (cf θ k).q0 := by exact_mod_cast recurrence hθ h k
    have hp : num θ (k+1) = ⌊(cf θ k).r⁻¹⌋ * num θ k + (cf θ k).p0 := rfl
    rw [err,hq,hp,Int.cast_add,Int.cast_mul,
      show (cf θ (k+1)).r = (cf θ k).r⁻¹ - ⌊(cf θ k).r⁻¹⌋ from rfl]
    unfold err at *
    rw [div_eq_mul_inv] at hk
    linear_combination hk
  induction n with
  | zero =>
    apply go
    change (↑(0 : ℕ) : ℝ) * θ - ↑(1 : ℤ) = -((↑(1 : ℕ) : ℝ) * θ - ↑(0 : ℤ)) / θ
    simp [hθ.ne_zero]
  | succ n ih =>
    apply go
    change err θ n = _
    rw [eq_div_iff (remainder hθ h (n+1)).1.ne_zero, ih]
    ring

theorem error_ne (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    err θ n ≠ 0 := by
  induction n with
  | zero =>
    simp [err, num, den, cf, hθ.ne_zero]
  | succ n ih =>
    rw [error_ratio hθ h]
    exact mul_ne_zero (neg_ne_zero.mpr (remainder hθ h _).1.ne_zero) ih

theorem error_sign (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    err θ n * err θ (n+1) < 0 := by
  rw [error_ratio hθ h, show err θ n * (-(cf θ (n+1)).r * err θ n) =
    -(cf θ (n+1)).r * (err θ n)^2 by ring]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (remainder hθ h _).2.1)
    (sq_pos_of_ne_zero (error_ne hθ h n))

theorem error_decr (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    |err θ (n+1)| < |err θ n| := by
  rw [error_ratio hθ h, abs_mul, abs_neg, abs_of_pos (remainder hθ h _).2.1]
  exact mul_lt_of_lt_one_left (abs_pos.mpr (error_ne hθ h _)) (remainder hθ h _).2.2

theorem error_bound (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    |err θ n| < 1 / (den θ (n+1) : ℝ) := by
  have hq : 0 < (den θ n : ℝ) := by exact_mod_cast den_pos hθ h n
  have hQ : 0 < (den θ (n+1) : ℝ) := by exact_mod_cast den_pos hθ h (n+1)
  have hid : (den θ (n+1) : ℝ) * err θ n - den θ n * err θ (n+1) = (-1 : ℝ)^n := by
    have hh : (num θ (n+1) : ℝ) * den θ n - num θ n * den θ (n+1) = (-1 : ℝ)^n := by
      exact_mod_cast determinant hθ h n
    unfold err
    linear_combination hh
  rw [error_ratio hθ h, show (den θ (n+1) : ℝ) * err θ n -
    den θ n * (-(cf θ (n+1)).r * err θ n) =
    (den θ (n+1) + den θ n * (cf θ (n+1)).r) * err θ n by ring] at hid
  have hr := (remainder hθ h (n+1)).2.1
  have h' := congrArg abs hid
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < den θ (n+1) + den θ n * (cf θ (n+1)).r),
    abs_pow, abs_neg, abs_one, one_pow] at h'
  rw [lt_div_iff₀ hQ]
  nlinarith [mul_pos (mul_pos hq hr) (abs_pos.mpr (error_ne hθ h n))]

theorem error_tendsto (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (err θ) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => den θ (n+1)) atTop atTop :=
    (den_tendsto hθ h).comp (tendsto_add_atTop_nat 1)
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_atTop_nhds_zero_nat.comp hd)
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun n => (error_bound hθ h n).le)

theorem converges (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (num θ n : ℝ) / den θ n) atTop (𝓝 θ) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_zero_iff_abs_tendsto_zero _).1 (error_tendsto hθ h))
    (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun n => ?_)
  have hq : 1 ≤ (den θ n : ℝ) := by exact_mod_cast den_pos hθ h n
  change dist ((num θ n : ℝ) / den θ n) θ ≤ |err θ n|
  rw [Real.dist_eq, abs_sub_comm]
  nth_rw 1 [← mul_div_cancel_right₀ θ (by linarith : (den θ n : ℝ) ≠ 0)]
  rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < den θ n)]
  rw [mul_comm θ]
  exact div_le_self (abs_nonneg _) hq

private theorem lower_of_opposite {u v a b : ℝ} (huv : u*v < 0)
    (ha : 1 ≤ |a|) (hab : a*b ≤ 0) : |u| ≤ |a*u + b*v| := by
  refine le_trans (b := |a*u|) ?_ ?_
  · rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) ha
  have hp : 0 ≤ (a*u)*(b*v) := by
    rw [show a * u * (b * v) = (a*b)*(u*v) by ring]
    exact mul_nonneg_of_nonpos_of_nonpos hab huv.le
  have hh : |a*u|^2 ≤ |a*u+b*v|^2 := by
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg (b*v)]
  nlinarith [abs_nonneg (a*u+b*v), abs_nonneg (a*u)]

theorem best (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (j k : ℤ) (hj : 0 < j) (hJ : j < den θ (n+1)) :
    |err θ n| ≤ |j * θ - k| := by
  let d : ℤ := (-1)^n
  have hd : d*d = 1 := by simp [d, ← mul_pow]
  have hd' : num θ (n+1) * den θ n - num θ n * den θ (n+1) = d := determinant hθ h n
  let a : ℤ := d * (j * num θ (n+1) - k * den θ (n+1))
  let b : ℤ := d * (k * den θ n - j * num θ n)
  have h1 : a * den θ n + b * den θ (n+1) = j := by
    unfold a b
    linear_combination (j*d)*hd' + j*hd
  have h2 : a * num θ n + b * num θ (n+1) = k := by
    unfold a b
    linear_combination (k*d)*hd' + k*hd
  have hs : (1 ≤ a ∧ b ≤ 0) ∨ (a ≤ -1 ∧ 1 ≤ b) := by
    by_cases hb : b ≤ 0
    · left
      refine ⟨?_, hb⟩
      by_contra! ha
      exact (not_le.mpr hj) (h1 ▸ add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by omega : a ≤ 0)
        (Int.natCast_nonneg _)) (mul_nonpos_of_nonpos_of_nonneg hb (Int.natCast_nonneg _)))
    · right
      refine ⟨?_, by omega⟩
      by_contra! ha
      have hle := le_mul_of_one_le_left (Int.natCast_nonneg (den θ (n+1))) (show 1 ≤ b by omega)
      linarith [mul_nonneg (by omega : 0 ≤ a) (Int.natCast_nonneg (den θ n))]
  have ha : 1 ≤ |(a : ℝ)| := by
    rcases hs with ⟨ha,_⟩ | ⟨ha,_⟩
    · exact le_trans (by exact_mod_cast ha : (1:ℝ) ≤ a) (le_abs_self _)
    · exact le_trans (by exact_mod_cast (show 1 ≤ -a by omega) : (1:ℝ) ≤ -(a:ℝ)) (neg_le_abs _)
  have hab : (a:ℝ)*b ≤ 0 := by
    have h' : a*b ≤ 0 := by
      rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact mul_nonpos_of_nonneg_of_nonpos (by omega) hb
      · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    exact_mod_cast h'
  have eqn : (j:ℝ)*θ - k = a * err θ n + b * err θ (n+1) := by
    rw [← h1, ← h2]
    unfold err
    push_cast
    ring
  rw [eqn]
  exact lower_of_opposite (error_sign hθ h n) ha hab

theorem return_norm (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖den θ n • (θ : AddCircle (1:ℝ))‖ = |err θ n| := by
  have h2 : (2:ℝ) ≤ den θ (n+1) := by
    have h2' : 2 ≤ den θ (n+1) := by have := den_pos hθ h n; have := den_lt hθ h hn; omega
    exact_mod_cast h2'
  have hc : (err θ n : AddCircle (1:ℝ)) = den θ n • (θ : AddCircle (1:ℝ)) := by
    have hi : ((num θ n : ℝ) : AddCircle (1:ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨num θ n, by simp⟩
    rw [err, AddCircle.coe_sub, hi, sub_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  rw [← hc, AddCircle.norm_coe_eq_abs_iff _ one_ne_zero, abs_one]
  exact (error_bound hθ h n).le.trans (one_div_le_one_div_of_le (by norm_num) h2)

end
end ANNS.ChapterIII.Dynamics.Convergents

namespace ANNS.ChapterIII.Dynamics

open Convergents

/-- ANNS Lemma III.3.1, including the best-approximation assertion. -/
theorem lemma_3_1 {θ : ℝ} (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ n, IsCoprime (num θ n) (den θ n : ℤ)) ∧
    Tendsto (den θ) atTop atTop ∧
    Tendsto (fun n => (num θ n : ℝ) / den θ n) atTop (𝓝 θ) ∧
    ∀ n : ℕ, 1 ≤ n → den θ n < den θ (n+1) ∧
      err θ n * err θ (n+1) < 0 ∧ |err θ (n+1)| < |err θ n| ∧
      |err θ n| < 1 / (den θ (n+1) : ℝ) ∧
      ∀ j k : ℤ, 0 < j → j < den θ (n+1) → |err θ n| ≤ |j * θ - k| :=
  ⟨bezout hθ h, den_tendsto hθ h, converges hθ h, fun n hn =>
    ⟨den_lt hθ h hn, error_sign hθ h n, error_decr hθ h n, error_bound hθ h n, best hθ h n⟩⟩

end ANNS.ChapterIII.Dynamics
