module

public import ANNS.ChapterIII.SamuelRecoverMinor

/-! # ANNS III.2.71–72. Persistence at equality and improvement off the controlled marker -/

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

namespace Passage

variable (a₁ : Passage α β f I J ε)
    (a₂ : Threshold w I H k f ε L) (b₀ : AtLeast (profile α I) H)
    (o : MonomialOrder ι)
include W a₁ a₂ b₀ o

/-- Persistence at points where the new ranks agree up to the cutoff. -/
theorem recover (e : ∀ i, i ≤ k → H i = profile β J i) :
    Threshold w I H k f ε (maximalIdeal B) := by
  have u : ∀ i, i ≤ k → H i = profile α I i := by
    by_cases a : IsUnit ε
    · rwa [a₁.ranks_away W a] at e
    exact Threshold.origin a₂ o b₀ (.inl a)
  obtain ⟨Z,t,_⟩ := w.square o u
  apply t.recover W a₁ a₂
  intro i hi
  rw [← e i hi,u i hi,w.profile_eq o]

/-- Once the controlled marker has disappeared, the profile improves strictly. -/
theorem improve (l : Window ι H k)
    (u : ¬ Threshold w I H k f ε (maximalIdeal B)) :
    Better (profile β J) H := by
  refine (a₁.minimum W a₂ b₀ l o).improve ?_
  intro e
  exact u (a₁.recover W a₂ b₀ o fun i _ => congrFun e.symm i)

end Passage

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
