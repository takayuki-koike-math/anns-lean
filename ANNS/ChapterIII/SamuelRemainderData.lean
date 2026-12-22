module

public import ANNS.ChapterIII.SamuelRemainderLow

/-! # ANNS III.2.71–72. Data for eliminating relations of arbitrary degree -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
variable {L M N : Submodule B (Multiset ι → B)}
variable {G : σ → Multiset ι → B} {C C₁ : σ → Multiset ι → Prop} {p : σ → Multiset ι}
open scoped Pointwise
variable [Fintype σ]

/-- Finite data needed for the comparison of shifts with equal leading
index. No base change or potential choice of derivations occurs in the data. -/
structure Prepared [IsLocalRing B] (o : MonomialOrder ι) (p : σ → Multiset ι)
    (G : σ → Multiset ι → B) (k : ℕ) : Prop where
  within : ∀ i, (p i).card ≤ k
  divisor : ∀ i, ∃ j, p j ≤ p i ∧ 2*(p j).card ≤ k
  head : ∀ i t, HeadAt o (p i+t) (push t (G i))
  weight : ∀ i t, Weight (maximalIdeal B) (p i+t).card (push t (G i))
  low : ∀ i t, (p i).card+t.card ≤ k →
    remainder p G (push t (G i)) ∈ approx (maximalIdeal B) (maximalIdeal B • pool G)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
