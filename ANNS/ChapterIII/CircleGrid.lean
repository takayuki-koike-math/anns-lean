module

public import ANNS.ChapterIII.CircleSemiconjugacy

/-! # Rearranging a near-rational orbit in a monotone factor

For a reduced approximation p/q we compare two q-orbits by matching each
to the same real grid in the image of H. Each matched pair is bounded by
two members of the first orbit. The sum of the resulting widths telescopes,
even when the monotone factor H has flat intervals.
-/

@[expose] public section

open Function Finset

namespace ANNS.ChapterIII.Dynamics.Denjoy

noncomputable section

/-- The inverse residue class of k under multiplication by p modulo q.
Here a is the inverse of p modulo q. -/
def index (a : ℤ) (q : ℕ) (k : ℤ) : ℕ := (a*k % (q:ℤ)).toNat

variable {a b p : ℤ} {q : ℕ}

theorem index_spec (ha : a*p + b*q = 1) (hq : 0 < q) (k : ℤ) :
    index a q k < q ∧ (q:ℤ) ∣ k - index a q k * p := by
  have hp : 0 < (q:ℤ) := by exact_mod_cast hq
  have hn := Int.emod_nonneg (a*k) hp.ne'
  have hl := Int.emod_lt_of_pos (a*k) hp
  constructor
  · unfold index
    omega
  · refine ⟨b*k + (a*k / q)*p, ?_⟩
    rw [index, Int.toNat_of_nonneg hn]
    linear_combination -k*ha - p*(Int.emod_add_mul_ediv (a*k) q)

theorem index_add (a : ℤ) (q : ℕ) (k : ℤ) :
    index a q (k+q) = index a q k := by
  unfold index
  rw [mul_add, Int.add_mul_emod_self_right]

theorem index_inj (ha : a*p + b*q = 1) (hq : 0 < q) (s : ℤ)
    (i j : ℕ) (hi : i < q) (hj : j < q)
    (e : index a q (i+s) = index a q (j+s)) : i = j := by
  obtain ⟨u,hu⟩ := (index_spec ha hq (i+s)).2
  obtain ⟨v,hv⟩ := (index_spec ha hq (j+s)).2
  rw [e] at hu
  have hm : (j:ℤ) ≡ i [ZMOD q] := Int.modEq_iff_dvd.mpr ⟨u-v, by linear_combination hu - hv⟩
  change (j:ℤ) % q = (i:ℤ) % q at hm
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hm
  omega

/-- A reordered orbit with integer lifts chosen so that H advances by
approximately k/q. -/
def grid (f : CircleDeg1Lift) (p a : ℤ) (q : ℕ) (x : ℝ) (k : ℤ) : ℝ :=
  f^[index a q k] x + (((k - index a q k * p) / (q:ℤ) : ℤ) : ℝ)

theorem grid_period (f : CircleDeg1Lift) (p a : ℤ) (hq : 0 < q) (x : ℝ) (k : ℤ) :
    grid f p a q x (k+q) = grid f p a q x k + 1 := by
  unfold grid
  rw [index_add, add_sub_right_comm, Int.add_ediv_of_dvd_right (dvd_refl (q:ℤ)),
    Int.ediv_self (by omega : (q:ℤ) ≠ 0), Int.cast_add, Int.cast_one, add_assoc]

theorem grid_sum (f : CircleDeg1Lift) (ha : a*p + b*q = 1) (hq : 0 < q)
    {φ : ℝ → ℝ} (hφ : Periodic φ 1) (x : ℝ) (s : ℤ) :
    ∑ i ∈ range q, φ (grid f p a q x (i+s)) =
    ∑ i ∈ range q, φ (f^[i] x) := by
  let e (i : Fin q) : Fin q := ⟨index a q (i.val+s), (index_spec ha hq _).1⟩
  have he : Injective e := fun i j h =>
    Fin.ext (index_inj ha hq s i.val j.val i.isLt j.isLt (congrArg Fin.val h))
  refine sum_bij (fun i _ => index a q (i+s)) (fun i _ =>
    mem_range.mpr (index_spec ha hq _).1) (fun i hi j hj =>
    index_inj ha hq s i j (mem_range.mp hi) (mem_range.mp hj)) ?_ ?_
  · intro j hj
    obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp he) ⟨j,mem_range.mp hj⟩
    exact ⟨i, mem_range.mpr i.isLt, congrArg Fin.val hi⟩
  · intro i _
    have h (z : ℤ) : Periodic φ (z:ℝ) := by simpa using hφ.zsmul z
    exact h _ _

theorem factor_iterate {f H : CircleDeg1Lift} {α : ℝ} (hs : ∀ x, H (f x) = H x + α)
    (n : ℕ) (x : ℝ) : H (f^[n] x) = H x + n*α := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', hs, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem grid_error {f H : CircleDeg1Lift} {α : ℝ} (hs : ∀ x, H (f x) = H x + α)
    (ha : a*p + b*q = 1) (hq : 0 < q) (he : |(q:ℝ)*α - p| < 1 / (q:ℝ)) (x : ℝ) (k : ℤ) :
    |(q:ℝ) * (H (grid f p a q x k) - H x) - k| < 1 := by
  obtain ⟨hi,hd⟩ := index_spec ha hq k
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hi' : (index a q k:ℝ) < q := by exact_mod_cast hi
  have hreal : ((((k - index a q k * p) / (q:ℤ) : ℤ) : ℝ) * q) = k - (index a q k:ℝ) * p := by
    exact_mod_cast Int.ediv_mul_cancel hd
  rw [grid, H.map_add_int, factor_iterate hs,
    show (q:ℝ)*(H x + index a q k * α + (((k - index a q k * p) / (q:ℤ) : ℤ):ℝ) - H x) - k =
      (index a q k:ℝ) * (q*α-p) by linear_combination hreal,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hi'.le (abs_nonneg _))
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ hq').mp he))

theorem grid_width {X : ℤ → ℝ} (hX : ∀ k, X (k+q) = X k + 1) (s : ℤ) (r : ℕ) :
    ∑ i ∈ range q, (X (i + s + (r:ℤ)) - X (i+s)) = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ht : (∑ i ∈ range q, (X ((i+1:ℕ) + s + (r:ℤ)) - X (i + s + (r:ℤ)))) = 1 := by
      rw [sum_range_sub (fun i : ℕ => X (i + s + (r:ℤ))) q]
      push_cast
      rw [zero_add, show (q:ℤ)+s+r = s+r+q by ring, hX]
      ring
    rw [Nat.cast_succ, Nat.cast_succ, ← ih, ← ht, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    rw [show (i:ℤ)+1+s+r = i+s+((r:ℤ)+1) by ring]
    ring

private theorem grid_gap {H : CircleDeg1Lift} (hq : (0:ℝ) < q)
    {x y t : ℝ} (hx : (q:ℝ)*H x < t) (hy : t < (q:ℝ)*H y) : x < y := by
  by_contra! h
  exact (hx.trans hy).not_ge (mul_le_mul_of_nonneg_left (H.monotone h) hq.le)

/-- Uniform bound for the oscillation of Birkhoff sums at good rational
approximations. Only a monotone factor and a Lipschitz observable are used. -/
theorem distortion {f H : CircleDeg1Lift} {α : ℝ} (hs : ∀ x, H (f x) = H x + α)
    (hcop : IsCoprime p (q:ℤ)) (hq : 0 < q) (he : |(q:ℝ)*α - p| < 1 / (q:ℝ))
    {φ : ℝ → ℝ} (hφ : Periodic φ 1) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x y, |φ x - φ y| ≤ L * |x-y|) (x y : ℝ) :
    (∑ i ∈ range q, φ (f^[i] x)) - (∑ i ∈ range q, φ (f^[i] y)) ≤ 8 * L := by
  obtain ⟨a,b,ha⟩ := hcop
  let X := grid f p a q x
  let Y := grid f p a q y
  let v := (q:ℝ)*(H x - H y)
  let s := ⌊v⌋
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hX (k : ℤ) : |(q:ℝ) * (H (X k) - H x) - k| < 1 := grid_error hs ha hq he x k
  have hY (k : ℤ) : |(q:ℝ) * (H (Y k) - H y) - k| < 1 := grid_error hs ha hq he y k
  have h₁ : (s:ℝ) ≤ (q:ℝ)*(H x - H y) := Int.floor_le v
  have h₂ : (q:ℝ)*(H x - H y) < (s:ℝ) + 1 := Int.lt_floor_add_one v
  rw [← grid_sum f ha hq hφ x 0, ← grid_sum f ha hq hφ y s, ← sum_sub_distrib]
  have hw : (∑ i ∈ range q, (X (i + (-4:ℤ) + (8:ℤ)) - X (i+(-4:ℤ)))) = 8 := by
    simpa only [Nat.cast_ofNat] using grid_width (grid_period f p a hq x) (-4) 8
  calc
    _ ≤ ∑ i ∈ range q, L * (X (i + (-4:ℤ) + (8:ℤ)) - X (i+(-4:ℤ))) := by
      apply sum_le_sum
      intro i _
      change φ (X (i+0)) - φ (Y (i+s)) ≤ _
      rw [add_zero]
      refine le_trans (le_abs_self _) ((hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hL))
      have l := (abs_lt.mp (hX (i+(-4:ℤ)))).2
      have u := (abs_lt.mp (hX (i+(-4:ℤ)+(8:ℤ)))).1
      obtain ⟨xl,xu⟩ := abs_lt.mp (hX i)
      obtain ⟨yl,yu⟩ := abs_lt.mp (hY (i+s))
      push_cast at l u yl yu xl xu ⊢
      have hlo : X (i+(-4:ℤ)) < X i := by
        apply grid_gap (H := H) hq' (t := q*H x + i - 2) <;> linarith
      have hhi : X i < X (i+(-4:ℤ)+(8:ℤ)) := by
        apply grid_gap (H := H) hq' (t := q*H x + i + 2) <;> linarith
      have hlo' : X (i+(-4:ℤ)) < Y (i+s) := by
        apply grid_gap (H := H) hq' (t := q*H x + i - 2) <;> linarith
      have hhi' : Y (i+s) < X (i+(-4:ℤ)+(8:ℤ)) := by
        apply grid_gap (H := H) hq' (t := q*H x + i + 2) <;> linarith
      exact abs_le.mpr ⟨by linarith only [hlo, hhi'], by linarith only [hlo', hhi]⟩
    _ = 8 * L := by rw [← mul_sum, hw, mul_comm]

end
end ANNS.ChapterIII.Dynamics.Denjoy
