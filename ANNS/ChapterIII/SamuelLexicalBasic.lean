module

public import ANNS.ChapterIII.SamuelCompactWindow

/-! # ANNS III.2.71–72. Lexicographic comparison of image ranks -/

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

/-- A rank increase at the first different degree is an improvement. -/
def Better (P₁ P₂ : ℕ → ℕ) : Prop := toLex P₂ < toLex P₁

def AtLeast (P₁ P₂ : ℕ → ℕ) : Prop := toLex P₂ ≤ toLex P₁

theorem better_iff : Better P₁ P₂ ↔
    ∃ k, (∀ i, i < k → P₂ i = P₁ i) ∧ P₂ k < P₁ k := Iff.rfl

theorem atLeast_iff : AtLeast P₁ P₂ ↔ ∀ k, (∀ i, i < k → P₂ i = P₁ i) → P₂ k ≤ P₁ k := by
  rw [AtLeast,← not_lt]
  change ¬ Better P₂ P₁ ↔ _
  rw [better_iff,not_exists]
  constructor
  · exact fun h k e => le_of_not_gt (fun q => h _ ⟨fun i hi => (e i hi).symm,q⟩)
  rintro h k ⟨e,q⟩
  exact q.not_ge (h k (fun i hi => (e i hi).symm))

theorem AtLeast.pointwise (h : P₂ ≤ P₁) : AtLeast P₁ P₂ :=
  atLeast_iff.mpr fun k _ => h k

theorem AtLeast.improve (h : AtLeast P₁ P₂) (e : P₁ ≠ P₂) : Better P₁ P₂ :=
  lt_of_le_of_ne h (fun u => e (toLex.injective u.symm))

theorem Better.trans (a : Better P₁ P₂) (b : Better P₂ P₃) : Better P₁ P₃ :=
  lt_trans b a

theorem Better.weaken (a : Better P₁ P₂) : AtLeast P₁ P₂ := le_of_lt a

theorem AtLeast.trans (a : AtLeast P₁ P₂) (b : AtLeast P₂ P₃) : AtLeast P₁ P₃ :=
  le_trans b a

theorem AtLeast.or_better (a : AtLeast P₁ P₂) : P₁ = P₂ ∨ Better P₁ P₂ :=
  or_iff_not_imp_left.mpr (fun e => a.improve e)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
