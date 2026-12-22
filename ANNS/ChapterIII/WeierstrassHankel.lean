module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import ANNS.ChapterI.RootContinuity

/-! # Counting distinct roots without choosing local branches

Weight every occurrence of a root by the same scalar. The largest
nonvanishing leading Hankel determinant counts exactly the different
roots of nonzero weight. No positivity or squarefreeness is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Matrix Finset
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {n : ℕ}

def active (z : Fin n → ℂ) (q : ℂ → ℂ) : Finset ℂ :=
  (univ.image z).filter (fun x => q x ≠ 0)

def hankel (z : Fin n → ℂ) (q : ℂ → ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => ∑ u, q (z u) * z u ^ (i.val + j.val)

def weight (z : Fin n → ℂ) (q : ℂ → ℂ) (x : ℂ) : ℂ :=
  ((univ.filter fun i => z i = x).card : ℂ) * q x

theorem active_bound (z : Fin n → ℂ) (q : ℂ → ℂ) : (active z q).card ≤ n := by
  apply (card_filter_le _ _).trans
  simpa using (card_image_le (s := univ) (f := z))

theorem weight_ne (z : Fin n → ℂ) (q : ℂ → ℂ) (x : active z q) :
    weight z q x ≠ 0 := by
  obtain ⟨h,hq⟩ := mem_filter.mp x.property
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have hpos : 0 < (univ.filter fun i => z i = x.val).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hq

theorem group_sum (z : Fin n → ℂ) (q : ℂ → ℂ) (m : ℕ) :
    (∑ u, q (z u) * z u ^ m) = ∑ x : active z q, weight z q x * x.val ^ m := by
  let F (x : ℂ) := weight z q x * x ^ m
  have h : ∀ u ∈ univ, z u ∈ univ.image z := fun u hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to' h (fun x => q x * x ^ m)]
  have hh : (∑ x ∈ active z q, F x) = ∑ x ∈ univ.image z, F x :=
    sum_filter_of_ne (fun x _ hx he => hx (by simp [F, weight, he]))
  rw [← sum_attach (active z q) F] at hh
  change _ = ∑ x ∈ (active z q).attach, F x.val
  rw [hh]
  apply sum_congr rfl
  intro x _
  rw [sum_const,nsmul_eq_mul]
  exact (mul_assoc _ _ _).symm

/-- Factorization through the distinct active roots. -/
theorem factor (z : Fin n → ℂ) (q : ℂ → ℂ) (k r : ℕ)
    (e : Fin r ≃ ↥(active z q)) :
    let V : Matrix (Fin r) (Fin k) ℂ := Matrix.of fun i j => (e i).val ^ j.val
    hankel z q k = Vᵀ * diagonal (fun i => weight z q (e i)) * V := by
  intro V
  ext i j
  change (∑ u, q (z u) * z u ^ (i.val + j.val)) = _
  rw [group_sum,Matrix.mul_apply]
  symm
  refine Fintype.sum_equiv e _ _ (fun u => ?_)
  rw [Matrix.mul_diagonal,Matrix.transpose_apply]
  simp only [V,Matrix.of_apply,pow_add]
  ring

theorem det_bound (z : Fin n → ℂ) (q : ℂ → ℂ) (k : ℕ)
    (h : (hankel z q k).det ≠ 0) : k ≤ (active z q).card := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (active z q))).symm
  have ht := (hankel z q k).rank_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  rw [Fintype.card_fin] at ht
  rw [← ht, factor z q k _ e]
  exact (Matrix.rank_mul_le_right _ _).trans
    ((Matrix.rank_le_card_height _).trans (Fintype.card_fin _).le)

theorem det_active (z : Fin n → ℂ) (q : ℂ → ℂ) :
    (hankel z q (active z q).card).det ≠ 0 := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (active z q))).symm
  let v := fun i => (e i).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have hn : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hv
  rw [factor z q _ _ e]
  change ((Matrix.vandermonde v)ᵀ * diagonal (fun i => weight z q (e i)) *
    Matrix.vandermonde v).det ≠ 0
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero hn (prod_ne_zero_iff.mpr fun i _ => weight_ne z q (e i))) hn

theorem active_card_eq {z w : Fin n → ℂ} {q p : ℂ → ℂ}
    (h : ∀ k : Fin (n+1), (hankel z q k.val).det = 0 ↔ (hankel w p k.val).det = 0) :
    (active z q).card = (active w p).card := by
  exact le_antisymm
    (det_bound w p _ (mt (h ⟨_,Nat.lt_succ_of_le (active_bound z q)⟩).mpr (det_active z q)))
    (det_bound z q _ (mt (h ⟨_,Nat.lt_succ_of_le (active_bound w p)⟩).mp (det_active w p)))

end ANNS.ChapterIII.Triangulations.WeierstrassLift
