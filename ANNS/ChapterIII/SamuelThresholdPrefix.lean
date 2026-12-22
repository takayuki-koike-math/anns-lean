module

public import ANNS.ChapterIII.SamuelThresholdBasic

/-! # ANNS III.2.71–72. Detecting the original prefix by unit minors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 515000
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

namespace Threshold

variable [IsLocalRing B] (a₀ : Threshold w I H k f ε L) (o : MonomialOrder ι)
include a₀ o

theorem origin (b₀ : AtLeast (profile α I) H)
    (t₀ : ε ∈ maximalIdeal B ∨ L ≤ maximalIdeal B) :
    ∀ i, i ≤ k → H i = profile α I i := by
  rw [w.profile_eq o] at b₀ ⊢
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q
    have e : ∀ i, i < d → H i = counts (w.diagram o I) i :=
      fun i l => ih i l (l.le.trans q)
    refine le_antisymm (atLeast_iff.mp b₀ d e) (le_of_not_gt ?_)
    intro h
    obtain ⟨z,hz,hp⟩ := w.pivots o I d
    refine (required_improve q e h).not_ge
      (Threshold.unit_bound (p := fun i : Positions (w.diagram o I) d => i.val.val)
        (z := z) a₀ t₀ (fun i => i.val.property.trans q) hz ?_)
    apply w.pivot_unit
    intro i j
    exact (hp j i).trans (by split_ifs <;> rfl)

theorem original_order (b₀ : AtLeast (profile α I) H)
    (t₀ : ε ∈ maximalIdeal B ∨ L ≤ maximalIdeal B) (l : d ≤ k) (e : H d = 0) :
    I ≤ maximalIdeal A ^ (d+1) :=
  (w.order_iff I d).mp ((Threshold.origin a₀ o b₀ t₀ d l).symm.trans e)

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
