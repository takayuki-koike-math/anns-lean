module

public import ANNS.ChapterIII.SamuelTriSamples

/-! # ANNS III.2.71–72. Basic estimates for the weighted filtration -/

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

namespace Weight

theorem mono (e : Weight J k g) (h : n ≤ k) : Weight J n g :=
  fun s => Ideal.pow_le_pow_right (Nat.sub_le_sub_right h _) (e s)

theorem constant (e : Weight J k g) : g 0 ∈ J ^ k := by
  simpa only [Multiset.card_zero,Nat.sub_zero] using e 0

theorem add (e : Weight J k g₁) (d : Weight J k g₂) : Weight J k (g₁ + g₂) :=
  fun i => Ideal.add_mem _ (e i) (d i)

theorem sub (e : Weight J k g₁) (d : Weight J k g₂) : Weight J k (g₁ - g₂) :=
  fun i => Ideal.sub_mem _ (e i) (d i)

theorem scale (e : Weight J k g) (t : b ∈ J^m) : Weight J (m+k) (b • g) := by
  intro i
  have q := Ideal.mul_mem_mul t (e i)
  rw [← pow_add] at q
  exact Ideal.pow_le_pow_right (by omega : m + k - i.card ≤ m + (k - i.card)) q

theorem of_low (e : ∀ s : Multiset ι, s.card < k → g s ∈ J ^ (k - s.card)) :
    Weight J k g := by
  intro s
  by_cases l : s.card < k
  · exact e s l
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt l),pow_zero,Ideal.one_eq_top]
  trivial

end Weight

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
