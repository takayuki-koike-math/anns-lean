module

public import ANNS.ChapterIII.SamuelSaturateOrder

/-! # ANNS III.2.71–72. Persistence of every order bound at the marker -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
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
variable {o : MonomialOrder ι}
variable {Z : Positions (w.diagram o I) k → A}
variable [IsLocalRing B]
variable {G : Positions (w.diagram o I) k → Multiset ι → B}
variable {T : Transport β ι}

theorem Passage.order_threshold [IsNoetherianRing B]
    (p₀ : Passage α β f I J ε) (W : Axes β ι) (o : MonomialOrder ι)
    (v₀ : Window ι (profile α I) k)
    (v₁ : Threshold w I (profile α I) k f ε (maximalIdeal B))
    (h : I ≤ maximalIdeal A ^ d) : J ≤ maximalIdeal B ^ d := by
  by_cases u : IsUnit ε
  · cases d with
    | zero => rw [pow_zero,Ideal.one_eq_top]; exact le_top
    | succ d => rwa [← W.order_iff,p₀.ranks_away W u,w.order_iff]
  obtain ⟨Z,G,t⟩ := p₀.dilated u v₀ v₁ o
  apply t.saturated_order W
  intro i
  by_contra! l
  have e := (w.leading_order o (t.base.leading i)).2
  exact e (Ideal.pow_le_pow_right l (h (t.base.square.inside i)))

theorem persistsHigh : PersistsHigh := by
  intro A B _ _ _ _ _ _ m k α β f I J ε w W q _ v u h
  exact q.order_threshold W MonomialOrder.lex v h ((w.order_iff I 1).mp u)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
