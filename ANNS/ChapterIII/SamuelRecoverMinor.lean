module

public import ANNS.ChapterIII.SamuelRecoverOrders

/-! # ANNS III.2.71–72. From the recovered orders to all marked minor conditions -/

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

include W

theorem Square.recover (a₀ : Square w I H k slot Z) (a₁ : Passage α β f I J ε)
    (a₂ : Threshold w I H k f ε L)
    (h : ∀ i, i ≤ k → profile β J i ≤ counts N i) :
    Threshold w I H k f ε (maximalIdeal B) := by
  obtain ⟨w₀,t₁⟩ := lifts a₁.lift w
  obtain ⟨G,d₁,_⟩ := a₀.quotient a₂
  have v := a₀.pivot_order W a₁ t₁ d₁ h
  intro σ _ p z _ hz
  choose V d₂ _ using fun i => a₀.residual a₂ (hz i)
  have u (i : σ) := a₀.residual_order W a₁ t₁ d₁ h (d₂ i) (hz i)
  have e : (fun i => scaled w f ε (z i)) = fun i => ε^(k+1) • V i +
      ∑ j, (ε^(slot j).card * f (w.op (slot j) (z i))) • G j :=
    funext fun i => decompose d₁ (d₂ i)
  rw [clears_iff_raised a₁.lift.regular,← scaled_det,e]
  exact expansion_bound u v (fun i hi => (a₀.levels i hi).le)
    (fun i j => f (w.op (slot j) (z i))) ε p

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
