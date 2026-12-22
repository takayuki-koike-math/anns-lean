module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # Separated finite nets with a uniform local cardinal bound

Compactness gives a cardinal bound for separated tuples by assigning distinct
centers of a finite cover. Normalization puts the local counting problem in
one fixed closed ball, independently of the net, its center and its scale.
-/

@[expose] public section

open Set Metric
open scoped Classical

namespace ANNS.ChapterIII.IntersectionCup.NetPacking

section Metric

variable {E : Type*} [MetricSpace E] {S : Set E}

/-- The labels may differ from the points, so normalization does not require
forming a finset image or transferring its cardinality. -/
theorem compact_packing_bound (hs : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : Finset E) (f : E → E), (∀ x ∈ P, f x ∈ S) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ε ≤ dist (f x) (f y)) → P.card ≤ N := by
  obtain ⟨T,_,ht,hcov⟩ :=
    Metric.finite_approx_of_totallyBounded hs.totallyBounded (ε / 2) (half_pos hε)
  let _ := ht.fintype
  refine ⟨Fintype.card T,?_⟩
  intro P f hf hsep
  have h (x : P) : ∃ y : T, dist (f x) y < ε / 2 := by
    obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hcov (hf x x.property))
    exact ⟨⟨y,hy⟩,mem_ball.mp he⟩
  choose g hg using h
  have hinj : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    by_contra hxy
    have hx := hg x
    rw [he] at hx
    have hy := hg y
    rw [dist_comm] at hy
    have hs' := hsep x x.property y y.property hxy
    linarith [dist_triangle (f x) (g y : E) (f y)]
  simpa using Fintype.card_le_of_injective g hinj

/-- Greedy insertion must end before the compact packing bound is exceeded. -/
theorem exists_separated_net (hs : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset E, (↑P : Set E) ⊆ S ∧
      (∀ x ∈ S, ∃ y ∈ P, dist x y ≤ ε) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ε ≤ dist x y := by
  obtain ⟨N,hN⟩ := compact_packing_bound hs hε
  by_contra hn
  have grow (n : ℕ) : ∃ P : Finset E, P.card = n ∧ (↑P : Set E) ⊆ S ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ε ≤ dist x y := by
    induction n with
    | zero => exact ⟨∅,by simp⟩
    | succ n ih =>
      obtain ⟨P,hcard,hP,hsep⟩ := ih
      have hmiss : ¬ ∀ x ∈ S, ∃ y ∈ P, dist x y ≤ ε :=
        fun h => hn ⟨P,hP,h,hsep⟩
      obtain ⟨x,hx⟩ := not_forall.mp hmiss
      have hxs : x ∈ S := by
        by_contra h
        exact hx (fun e => (h e).elim)
      have hfar (y : E) (hy : y ∈ P) : ε < dist x y :=
        lt_of_not_ge fun h => hx (fun _ => ⟨y,hy,h⟩)
      have hnew : x ∉ P := fun h =>
        (not_lt_of_ge hε.le) (by simpa using hfar x h)
      refine ⟨insert x P,by rw [Finset.card_insert_of_notMem hnew,hcard],?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hxs
        · exact hP hy
      · intro y hy z hz hne
        rcases Finset.mem_insert.mp hy with ey | hyt <;>
          rcases Finset.mem_insert.mp hz with ez | hzt
        · exact (hne (ey.trans ez.symm)).elim
        · rw [ey]
          exact (hfar z hzt).le
        · rw [ez,dist_comm]
          exact (hfar y hyt).le
        · exact hsep y hyt z hzt hne
  obtain ⟨P,hcard,hP,hsep⟩ := grow (N+1)
  have h := hN P id (fun _ hx => hP hx) hsep
  rw [hcard] at h
  exact (Nat.not_succ_le_self N) h

end Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The bound depends only on the ambient normed space and the radius
multiplier. Every separated finset satisfies it, regardless of the net. -/
theorem uniform_packing_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (R : ℝ) :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε → ∀ P : Finset E,
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ε ≤ dist x y) →
      ∀ x : E, (P.filter fun y => dist x y ≤ R * ε).card ≤ N := by
  obtain ⟨N,hN⟩ := compact_packing_bound (isCompact_closedBall (0 : E) R) zero_lt_one
  refine ⟨N,?_⟩
  intro ε hε P hsep x
  apply hN _ (fun y => ε⁻¹ • (y - x))
  · intro y hy
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
      ← div_eq_inv_mul,div_le_iff₀ hε,← dist_eq_norm,dist_comm]
    exact (Finset.mem_filter.mp hy).2
  · intro y hy z hz hne
    rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hε.le),← div_eq_inv_mul,le_div_iff₀ hε,
      one_mul,← dist_eq_norm]
    exact hsep y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 hne

theorem exists_net {S : Set E} (hs : IsCompact S) :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ P : Finset E, (↑P : Set E) ⊆ S ∧
      (∀ x ∈ S, ∃ y ∈ P, dist x y ≤ ε) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ε ≤ dist x y) ∧
      ∀ x : E, (P.filter fun y => dist x y ≤ 12 * ε).card ≤ N := by
  obtain ⟨N,hN⟩ := uniform_packing_bound E 12
  refine ⟨N,?_⟩
  intro ε hε
  obtain ⟨P,hP,hcov,hsep⟩ := exists_separated_net hs hε
  exact ⟨P,hP,hcov,hsep,hN ε hε P hsep⟩

end ANNS.ChapterIII.IntersectionCup.NetPacking
