module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.Abel

/-! # ANNS IV.2.14. Separated complete descending ideals for the rings of compatible sections -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {R : Type*} [CommRing R]

/-- Our stage of index n consists of functions modulo order n+1.
The term of index zero of the filtration is therefore the full ring. -/
structure Filtration (R : Type*) [CommRing R] where
  F : ℕ → Ideal R
  zero : F 0 = ⊤
  mono : Antitone F
  sep : ∀ x, (∀ n, x ∈ F n) → x = 0
  complete : ∀ a : ℕ → R, (∀ m n, m ≤ n → a m - a n ∈ F m) →
    ∃ x, ∀ n, a n - x ∈ F n

namespace Filtration

theorem successive (T : Filtration R) {a : ℕ → R}
    (h : ∀ n, a (n+1) - a n ∈ T.F n) {m n : ℕ} (hm : m ≤ n) :
    a m - a n ∈ T.F m := by
  induction n, hm using Nat.le_induction with
  | base => simpa only [sub_self] using (T.F m).zero_mem
  | succ n le ih =>
      rw [show a m - a (n+1) = (a m - a n) - (a (n+1) - a n) by abel]
      exact (T.F m).sub_mem ih (T.mono le (h n))

/-- A fixed shift in the order of all errors still gives convergence. -/
theorem delayed (T : Filtration R) (d : ℕ) (a : ℕ → R)
    (h : ∀ n, a (n+1) - a n ∈ T.F (n-d)) :
    ∃ x, ∀ n, a (n+d) - x ∈ T.F n := by
  refine T.complete (fun n => a (n+d)) (fun _ _ ht => T.successive (a := fun n => a (n+d)) ?_ ht)
  intro n
  rw [show n+1+d = n+d+1 by omega]
  simpa only [Nat.add_sub_cancel] using h (n+d)

theorem powers_complete (T : Filtration R) {I : Ideal R}
    (h : ∀ n, T.F n = I ^ n) : IsAdicComplete I R where
  haus' x hx := T.sep x fun n => by
    have h' := hx n
    rw [SModEq.sub_mem,sub_zero,Ideal.smul_eq_mul, Ideal.mul_top] at h'
    rwa [h n]
  prec' a ha := by
    obtain ⟨x,hx⟩ := T.complete a (by
      intro m n hmn
      have h' := ha hmn
      rw [SModEq.sub_mem,Ideal.smul_eq_mul, Ideal.mul_top] at h'
      rwa [h m])
    exact ⟨x,fun n => by rw [SModEq.sub_mem,Ideal.smul_eq_mul, Ideal.mul_top,← h n]; exact hx n⟩

end Filtration

end ANNS.ChapterIV.SteinLimit
