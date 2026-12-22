module

public import ANNS.ChapterIII.CupFundamentalCycle

/-! # ANNS III.2, (202)–(203). Trace formula for a finite ordered product -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Function
open scoped Simplicial BigOperators Classical
namespace ANNS.ChapterIII.IntersectionCup

open ANNS.Integral.SimplicialCochains

variable {n m p q r : ℕ}

universe u v
variable {X Y : SSet.{u}} {F : Type v} [Ring F]

open ANNS.Integral.NonnegativeCohomology (cycles boundary boundaries classOf)


variable {I : Type*} (l : X _⦋0⦌ → I)

variable {K T : Type*} [Fintype T]

/-- The integer lies in the original simplicial integral cohomology,
before the change of coefficients to the field of forms. -/
theorem period_formula (z : K → Z X ℤ 2) (w : (ks : List K) → Cochain X F (2*ks.length))
    (base : ∀ s,w [] s = 1)
    (step : ∀ k ks,Descent l (z k) (w (k::ks)) (w ks))
    (ks : List K) (c : Chain X (2*ks.length)) (h : NoBoundary c) :
    valueAt F c (w ks) =
      (evaluate ℤ c h (cupProduct (proj X ℤ 2 ∘ z) ks) : F) := by
  rw [← proj_product]
  exact (lift_periods l z w base step ks).eval c h

theorem sum_formula (z : K → Z X ℤ 2) (w : (ks : List K) → Cochain X F (2*ks.length))
    (base : ∀ s,w [] s = 1)
    (step : ∀ k ks,Descent l (z k) (w (k::ks)) (w ks))
    (ks : List K) (σ : T → X _⦋2*ks.length⦌) (o : T → ℤ)
    (h : NoBoundary (chain σ o)) :
    ∑ i : T,o i • w ks (σ i) =
      (evaluate ℤ (chain σ o) h (cupProduct (proj X ℤ 2 ∘ z) ks) : F) := by
  rw [← valueAt_chain]
  exact period_formula l z w base step ks _ h

/-- On a closed triangulation the face pairing suffices. -/
theorem sum_integer (z : K → Z X ℤ 2) (w : (ks : List K) → Cochain X F (2*ks.length))
    (base : ∀ s,w [] s = 1)
    (step : ∀ k ks,Descent l (z k) (w (k::ks)) (w ks))
    (k : K) (ks : List K) (σ : T → X _⦋2*ks.length+2⦌) (o : T → ℤ)
    (h : Paired σ o) :
    ∃ a : ℤ,∑ i : T,o i • w (k::ks) (σ i) = (a : F) :=
  ⟨_,sum_formula l z w base step (k::ks) σ o h.closed⟩

end ANNS.ChapterIII.IntersectionCup
