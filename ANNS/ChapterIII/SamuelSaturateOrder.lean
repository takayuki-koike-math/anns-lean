module

public import ANNS.ChapterIII.SamuelSaturateRows

/-! # ANNS III.2.71–72. Vanishing order of the entire saturated ideal -/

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

theorem Dilated.saturated_order [IsNoetherianRing B]
    (a₀ : Dilated w β f I J ε o k Z G) (W : Axes β ι)
    (u : ∀ i : Positions (w.diagram o I) k, d ≤ (slot i).card) :
    J ≤ maximalIdeal B ^ d := by
  intro b hb
  obtain ⟨n,e⟩ := (a₀.passage.saturated b).mp hb
  have r : ε^n ≠ 0 := nonZeroDivisors.ne_zero (pow_mem a₀.passage.lift.regular _)
  obtain ⟨s,q⟩ := W.has_leading o r
  obtain ⟨g,h,l,v⟩ := a₀.finite_rows e (s.card+d+s.card*s.card)
  apply W.cancel_order q
  rw [← l]
  apply (a₀.prepared W).gain u h s.card
  intro t ht
  obtain ⟨x,f⟩ := v t ht
  rw [f]
  exact Ideal.mul_mem_right _ _ (W.leading_order o q).1

theorem Dilated.high [IsNoetherianRing B] (a₀ : Dilated w β f I J ε o k Z G)
    (W : Axes β ι) (h : profile α I 1 = 0) : J ≤ maximalIdeal B ^ 2 :=
  a₀.saturated_order W (a₀.order_two h)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
