module

public import ANNS.ChapterIII.SamuelDivideColumns

/-! # ANNS III.2.71–72. Lexicographic rank bound under the minor divisibilities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}
variable {H H₁ : ℕ → ℕ} {N : Set (Multiset ι)} {ν : σ → ℕ}

variable {L J : Ideal B} {b c ε : B}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable {w : Axes α ι} {p : σ → Multiset ι} {z : σ → A}

variable [Fintype σ] [DecidableEq σ]

variable {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
    {w₀ : Transport β ι}

variable [IsLocalRing B] [IsNoetherianRing B] (W : Axes β ι)
include W

theorem Columns.lower (a₀ : Columns w₀ J N k)
    (e : ∀ i, i ≤ k → H i = counts N i) (l : Window ι H k)
    (o : MonomialOrder ι) :
    AtLeast (profile β J) H := by
  rw [W.profile_eq o]
  apply l.prefix (W.upper o J)
  intro d hd r
  rw [← W.profile_eq o] at r ⊢
  rw [e d hd]
  exact (a₀.truncate hd).bound W fun i hi => (e i (hi.le.trans hd)).symm.trans (r i hi)

theorem Passage.minimum (a₁ : Passage α β f I J ε)
    (a₂ : Threshold w I H k f ε L) (b₀ : AtLeast (profile α I) H)
    (l : Window ι H k) (o : MonomialOrder ι) :
    AtLeast (profile β J) H := by
  by_cases h : IsUnit ε
  · rwa [a₁.ranks_away W h]
  obtain ⟨w₀,t₁⟩ := lifts a₁.lift w
  have e := Threshold.origin a₂ o b₀ (.inl h)
  have c₀ := a₁.columns t₁ a₂ e o
  rw [w.profile_eq o] at e
  exact c₀.lower W e l o

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
