module

public import ANNS.ChapterIII.SamuelTriOrder

/-! # ANNS III.2.71–72. Equivalence of the order filtrations under transport -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B}
variable {w : Transport β ι}
variable {L : List ι}

namespace Transport

variable (w)

/-- A fixed enumeration for each multiset is enough to read all the jets. -/
def probe (g : Multiset ι → B) (s : Multiset ι) := w.read s.toList g

theorem probe_order (g : Multiset ι → B) (s : Multiset ι) (hs : s.card ≤ n)
    (h : ∀ t : Multiset ι, t.card < s.card → g t ∈ J ^ (n-t.card)) :
    w.probe g s - g s ∈ J ^ (n - s.card) := by
  have e := w.triangular (J := J) (k := n-s.card) s.toList g
  rw [Multiset.length_toList,Multiset.coe_toList,Nat.sub_add_cancel hs] at e
  exact e h

theorem weight_iff (J : Ideal B) (n : ℕ) (g : Multiset ι → B) :
    Weight J n g ↔ Weight J n (w.probe g) := by
  constructor
  · intro e s
    by_cases h : s.card ≤ n
    · have a := (J ^ (n - s.card)).add_mem
        (w.probe_order g s h (fun t _ => e t)) (e s)
      rwa [sub_add_cancel] at a
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),pow_zero,Ideal.one_eq_top]
    trivial
  intro e s
  suffices u : ∀ d : ℕ, ∀ t : Multiset ι, t.card = d → g t ∈ J ^ (n-d) from u _ s rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rintro t rfl
    by_cases h : t.card ≤ n
    · have a := (J ^ (n - t.card)).sub_mem (e t)
        (w.probe_order g t h (fun s hs => ih s.card hs s rfl))
      rwa [sub_sub_cancel] at a
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),pow_zero,Ideal.one_eq_top]
    trivial

theorem probes (J : Ideal B) (k : ℕ) (g : Multiset ι → B) :
    Weight J (k+1) g ↔
      ∀ s : Cut ι k, w.probe g s.val ∈ J ^ (k-s.val.card+1) := by
  rw [w.weight_iff J (k+1) g]
  constructor
  · intro t s
    rw [show k-s.val.card+1 = k+1-s.val.card by have := s.property; omega]
    exact t _
  intro t s
  by_cases e : s.card ≤ k
  · rw [show k+1-s.card = k-s.card+1 by omega]
    exact t ⟨s,e⟩
  rw [Nat.sub_eq_zero_of_le (by omega : k+1 ≤ s.card),pow_zero,Ideal.one_eq_top]
  trivial

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
