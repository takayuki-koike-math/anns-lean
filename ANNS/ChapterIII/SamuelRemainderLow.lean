module

public import ANNS.ChapterIII.SamuelRemainderPower

/-! # ANNS III.2.71–72. Lifting the relations of degree through the cutoff -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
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

/-- For every shift whose leading degree remains within the cutoff,
the relation obtained by projection lifts with coefficients in the
maximal ideal, up to any given total weight. -/
theorem Dilated.low_relation [IsNoetherianRing B]
    (a₀ : Dilated w β f I J ε o k Z G) (W : Axes β ι)
    (i : Positions (w.diagram o I) k) (t : Multiset ι) (l : (slot i).card+t.card ≤ k) :
    remainder slot G (push t (G i)) ∈ approx (maximalIdeal B) (maximalIdeal B • pool G) := by
  apply remove_power W o a₀.passage.lift.regular a₀.nonunit l
  rw [← map_smul]
  exact remainder_approx a₀.delta a₀.weight (a₀.shifted i t)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
