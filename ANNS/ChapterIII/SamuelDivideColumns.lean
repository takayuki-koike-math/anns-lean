module

public import ANNS.ChapterIII.SamuelDivideRemainder

/-! # ANNS III.2.71–72. Existence of the transported frame with exact pivot entries -/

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

namespace Square

variable (a₀ : Square w I H k p z) (a₂ : Threshold w I H k f ε L)
include a₀ a₂

theorem quotient :
    ∃ G : σ → Multiset ι → B,
      (∀ j, Divided f ε (p j).card (w.normalized p z j) (G j)) ∧
        ∀ j, Weight L (p j).card (G j) := by
  choose G d h using fun j => divide (a₀.entry_bound a₂ j)
  exact ⟨G,d,h⟩

theorem residual (ha : a ∈ I) :
    ∃ g, Divided f ε (k+1) (w.residueColumn p z a) g ∧ Weight L (k+1) g :=
  divide (a₀.remainder_bound a₂ ha)

end Square

variable {Z : Positions N k → A} {G : Positions N k → Multiset ι → B}

theorem Square.columns (a₀ : Square w I H k slot Z) (a₁ : Passage α β f I J ε)
    (t₁ : Lifts w f ε w₀)
    (d₁ : ∀ j, Divided f ε (slot j).card (w.normalized slot Z j) (G j)) :
    Columns w₀ J N k :=
  fun i => ⟨G i,a₀.divided_mem a₁ t₁ i (d₁ i),a₀.divided_slot a₁ i (d₁ i)⟩

theorem Passage.columns (a₁ : Passage α β f I J ε) (t₁ : Lifts w f ε w₀)
    (a₂ : Threshold w I H k f ε L) (e : ∀ i, i ≤ k → H i = profile α I i)
    (o : MonomialOrder ι) : Columns w₀ J (w.diagram o I) k := by
  obtain ⟨Z,a₀,_⟩ := w.square o e
  obtain ⟨G,d₁,_⟩ := a₀.quotient a₂
  exact a₀.columns a₁ t₁ d₁

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
