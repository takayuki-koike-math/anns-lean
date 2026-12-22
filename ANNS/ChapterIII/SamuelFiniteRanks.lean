module

public import ANNS.ChapterIII.SamuelFiniteFirst

/-! # ANNS III.2.71–72. The finite list detects old ranks and forces strict improvement -/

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
variable {C : ℕ}

namespace Checks

variable [IsLocalRing B] (w : Axes α ι)
    (b₀ : Fintype.card (Cut ι k) ≤ C) (u₁ : AtLeast (profile α I) H)
    (o : MonomialOrder ι)
include w b₀ u₁ o

theorem origin (c₁ : Checks α I H k C f ε (maximalIdeal B)) :
    ∀ i, i ≤ k → H i = profile α I i :=
  Threshold.origin (Checks.threshold w b₀ c₁) o u₁ (.inr le_rfl)

theorem base_iff : Checks α I H k C (RingHom.id A) 1 (maximalIdeal A) ↔
    ∀ i, i ≤ k → H i = profile α I i :=
  (checks_iff w b₀).trans (Threshold.base_iff w o u₁)

variable [IsNoetherianRing B] (W : Axes β ι) (a₁ : Passage α β f I J ε)
    (c₁ : Checks α I H k C f ε L)
include W a₁ c₁

theorem recover (e : ∀ i, i ≤ k → H i = profile β J i) :
    Checks α I H k C f ε (maximalIdeal B) :=
  Threshold.checks (a₁.recover W (Checks.threshold w b₀ c₁) u₁ o e) C

theorem improve (l : Window ι H k) (q : ¬ Checks α I H k C f ε (maximalIdeal B)) :
    Better (profile β J) H :=
  a₁.improve W (Checks.threshold w b₀ c₁) u₁ o l fun h => q (Threshold.checks h C)

end Checks

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
