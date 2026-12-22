module

public import ANNS.ChapterIII.CircleDenjoy

/-! # Short arcs covering a full turn (ANNS III.3.4)

A window of radius 2/q in the conjugating coordinate suffices. Its first q
images cover a whole turn after translations by integers. Their lengths add
to at most eight. Neither the conjugacy nor its inverse is assumed to map
null sets to null sets.
-/

@[expose] public section

open Function Finset
open Set (Icc)

namespace ANNS.ChapterIII.Dynamics.Denjoy

noncomputable section

/-- A grid window for an approximation with denominator q. The real endpoints
A and B are those of the inverse image of a closed interval in factor coordinates. -/
structure Window (H : CircleDeg1Lift) (q : ℕ) (x A B : ℝ) : Prop where
  positive : 0 < q
  left : (q:ℝ) * (H A - H x) = -2
  right : (q:ℝ) * (H B - H x) = 2

variable {H f : CircleDeg1Lift} {a b p : ℤ} {q : ℕ} {x A B α : ℝ}

theorem Window.ordered (w : Window H q x A B) : A < x ∧ x < B := by
  have hq : (0:ℝ) < q := by exact_mod_cast w.positive
  constructor
  · by_contra! h
    linarith [w.left, mul_nonneg hq.le (sub_nonneg.mpr (H.monotone h))]
  · by_contra! h
    linarith [w.right, mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr (H.monotone h))]

private theorem grid_slot (hq : 0 < q) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ (q:ℝ)) :
    ∃ i ∈ range q, (i:ℝ) ≤ u ∧ u ≤ i + 1 := by
  rcases hv.eq_or_lt with rfl|hlt
  · refine ⟨q-1,mem_range.mpr (by omega),?_,?_⟩
    · exact_mod_cast (show q-1 ≤ q by omega)
    · exact_mod_cast (show q ≤ q-1+1 by omega)
  have hi : 0 ≤ ⌊u⌋ := Int.le_floor.mpr (by simpa using hu)
  have hi' : ⌊u⌋ < (q:ℤ) := by
    have h' := (Int.floor_le u).trans_lt hlt
    exact_mod_cast h'
  have he : (⌊u⌋.toNat:ℝ) = (⌊u⌋:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hi
  exact ⟨⌊u⌋.toNat, mem_range.mpr (by omega), he.trans_le (Int.floor_le u),
    by rw [he]; exact (Int.lt_floor_add_one u).le⟩

/-- After integer shifts, the first q images of the window cover [x,x+1]. -/
theorem window_covers (hs : ∀ z, H (f z) = H z + α)
    (ha : a*p + b*q = 1) (he : |(q:ℝ)*α - p| < 1 / (q:ℝ))
    (w : Window H q x A B) (u : ℝ) (hu : u ∈ Icc x (x+1)) :
    ∃ i ∈ range q, grid f p a q A i ≤ u ∧ u ≤ grid f p a q B i := by
  have hq : (0:ℝ) < q := by exact_mod_cast w.positive
  have h₁ : 0 ≤ (q:ℝ) * (H u - H x) :=
    mul_nonneg hq.le (sub_nonneg.mpr (H.monotone hu.1))
  have h₂ : (q:ℝ) * (H u - H x) ≤ q := by
    have h := H.monotone hu.2
    rw [H.map_add_one] at h
    exact mul_le_of_le_one_right hq.le (by linarith)
  obtain ⟨i,hi,hl,hr⟩ := grid_slot w.positive h₁ h₂
  have hA := (abs_lt.mp (grid_error hs ha w.positive he A i)).2
  have hB := (abs_lt.mp (grid_error hs ha w.positive he B i)).1
  push_cast at hA hB
  refine ⟨i,hi,?_,?_⟩
  · by_contra! h
    linarith only [w.left,hl,hA,mul_le_mul_of_nonneg_left (H.monotone h.le) hq.le]
  · by_contra! h
    linarith only [w.right,hr,hB,mul_le_mul_of_nonneg_left (H.monotone h.le) hq.le]

theorem window_bound (hs : ∀ z, H (f z) = H z + α)
    (ha : a*p + b*q = 1) (he : |(q:ℝ)*α - p| < 1 / (q:ℝ))
    (w : Window H q x A B) :
    ∑ i ∈ range q, (f^[i] B - f^[i] A) ≤ 8 := by
  have hq : (0:ℝ) < q := by exact_mod_cast w.positive
  let X := grid f p a q x
  let e (i : Fin q) : Fin q := ⟨index a q (i.val+0), (index_spec ha w.positive _).1⟩
  have hin : Injective e := fun i j h =>
    Fin.ext (index_inj ha w.positive 0 i.val j.val i.isLt j.isLt (congrArg Fin.val h))
  have hx : ∑ i ∈ range q, (grid f p a q B i - grid f p a q A i) =
      ∑ i ∈ range q, (f^[i] B - f^[i] A) := by
    refine sum_bij (fun i _ => index a q (i+0)) (fun i _ =>
      mem_range.mpr (index_spec ha w.positive _).1) (fun i hi j hj =>
      index_inj ha w.positive 0 i j (mem_range.mp hi) (mem_range.mp hj)) ?_ ?_
    · intro j hj
      obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp hin) ⟨j,mem_range.mp hj⟩
      exact ⟨i,mem_range.mpr i.isLt,congrArg Fin.val hi⟩
    · intro i _
      rw [add_zero,grid,grid,add_sub_add_right_eq_sub]
  rw [← hx]
  calc
    _ ≤ ∑ i ∈ range q, (X (i + (-4:ℤ) + (8:ℤ)) - X (i+(-4:ℤ))) := by
      apply sum_le_sum
      intro i _
      have hl := (abs_lt.mp (grid_error hs ha w.positive he x (i+(-4:ℤ)))).2
      have hr := (abs_lt.mp (grid_error hs ha w.positive he x (i+(-4:ℤ)+8))).1
      have hA := (abs_lt.mp (grid_error hs ha w.positive he A i)).1
      have hB := (abs_lt.mp (grid_error hs ha w.positive he B i)).2
      push_cast at hl hr hA hB
      unfold X
      apply sub_le_sub
      · by_contra! h
        linarith only [w.right,hr,hB,mul_le_mul_of_nonneg_left (H.monotone h.le) hq.le]
      · by_contra! h
        linarith only [w.left,hl,hA,mul_le_mul_of_nonneg_left (H.monotone h.le) hq.le]
    _ = 8 := by
      simpa only [Nat.cast_ofNat] using grid_width (grid_period f p a w.positive x) (-4) 8

/-- Distortion on any of the first q levels of a window. -/
theorem window_distortion (hw : ∑ i ∈ range q, (f^[i] B - f^[i] A) ≤ 8)
    (hab : A ≤ B) {L : ℝ} (hL : 0 ≤ L) {φ : ℝ → ℝ}
    (hl : ∀ x y, |φ x - φ y| ≤ L * |x-y|) (n : ℕ) (hn : n ≤ q)
    (u v : ℝ) (hu : u ∈ Icc A B) (hv : v ∈ Icc A B) :
    (∑ i ∈ range n, φ (f^[i] u)) - (∑ i ∈ range n, φ (f^[i] v)) ≤ 8*L := by
  have hm (i : ℕ) : Monotone f^[i] := f.monotone.iterate i
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range n, L * (f^[i] B - f^[i] A) := by
      apply sum_le_sum
      intro i _
      refine le_trans (le_abs_self _) ((hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hL))
      exact abs_le.mpr ⟨by linarith [(hm i) hv.2,(hm i) hu.1],by linarith [(hm i) hu.2,(hm i) hv.1]⟩
    _ ≤ ∑ i ∈ range q, L * (f^[i] B - f^[i] A) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ =>
        mul_nonneg hL (sub_nonneg.mpr ((hm i) hab)))
    _ ≤ 8 * L := by rw [← mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right hw hL

end
end ANNS.ChapterIII.Dynamics.Denjoy
