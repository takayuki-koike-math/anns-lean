module

public import ANNS.ChapterIII.SamuelExpandTotal

/-! # ANNS III.2.71–72. Column orders from a truncated comparison of ranks -/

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
variable [IsLocalRing B] [IsNoetherianRing B]
    {w₀ : Transport β ι} (W : Axes β ι)
    {Z : Positions N k → A} {G : Positions N k → Multiset ι → B}

namespace Square

variable (a₀ : Square w I H k slot Z) (a₁ : Passage α β f I J ε)
    (t₁ : Lifts w f ε w₀)
    (d₁ : ∀ j, Divided f ε (slot j).card (w.normalized slot Z j) (G j))
    (h : ∀ i, i ≤ k → profile β J i ≤ counts N i)
include a₀ a₁ W t₁ d₁ h

theorem pivot_order (i : Positions N k) : Weight (maximalIdeal B) (slot i).card (G i) :=
  (a₀.columns a₁ t₁ d₁).column_weight W h
    (a₀.divided_mem a₁ t₁ i (d₁ i)) i (a₀.divided_slot a₁ i (d₁ i))

theorem residual_order {g : Multiset ι → B}
    (d₂ : Divided f ε (k+1) (w.residueColumn slot Z a) g) (ha : a ∈ I) :
    Weight (maximalIdeal B) (k+1) g :=
  (a₀.columns a₁ t₁ d₁).restore W h
    (a₀.rest_mem a₁ d₁ d₂ t₁ ha) (a₀.rest_slot a₁ d₂)

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
