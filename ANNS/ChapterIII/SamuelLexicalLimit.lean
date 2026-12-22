module

public import ANNS.ChapterIII.SamuelLexicalBasic

/-! # ANNS III.2.71–72. Lexicographic lower bounds pass to limits -/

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

open Filter Topology
variable [Fintype ι] {D G : Set (Multiset ι)} {N : ℕ → Set (Multiset ι)}
variable {H : ℕ → ℕ}
variable {P₁ P₂ P₃ : ℕ → ℕ}

theorem Better.witness (e : Better P₁ P₂) :
    ∃ k, (∀ i, i < k → P₂ i = P₁ i) ∧ P₂ k < P₁ k := better_iff.mp e

theorem AtLeast.strict (a : AtLeast P₁ P₂) (b : Better P₂ P₃) : Better P₁ P₃ :=
  lt_of_lt_of_le b a

theorem Better.strict (a : Better P₁ P₂) (b : AtLeast P₂ P₃) : Better P₁ P₃ :=
  lt_of_le_of_lt b a

theorem Window.prefix (w : Window ι H k) (u : IsUpperSet D)
    (h : ∀ r, r ≤ k → (∀ i, i < r → H i = counts D i) → H r ≤ counts D r) :
    AtLeast (counts D) H := by
  apply atLeast_iff.mpr
  intro r e
  rcases le_or_gt r k with b | b
  · exact h _ b e
  exact w.compare D u (fun i hi => (e i (hi.trans_lt b)).symm) r

theorem Stabilizes.later (e : Stabilizes N D) (b : Better P₁ (counts D)) :
    ∀ᶠ j in atTop, Better P₁ (counts (N j)) := by
  obtain ⟨k,h,t⟩ := b.witness
  have r : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (k+1), counts (N j) i = counts D i :=
    (Finset.range _).eventually_all.mpr fun i _ => e.rank i
  filter_upwards [r] with j hj
  exact better_iff.mpr ⟨k,fun i hi => (hj i (Finset.mem_range.mpr (by omega))).trans (h i hi),
    (hj k (Finset.mem_range.mpr (by omega))).trans_lt t⟩

theorem Stabilizes.lower (e : Stabilizes N D)
    (h : ∀ᶠ j in atTop, AtLeast (counts (N j)) H) : AtLeast (counts D) H := by
  by_contra t
  obtain ⟨j,a,b⟩ := ((e.later (show Better H (counts D) from lt_of_not_ge t)).and h).exists
  exact (not_lt_of_ge b) a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
