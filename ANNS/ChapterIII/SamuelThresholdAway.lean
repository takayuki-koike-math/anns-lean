module

public import ANNS.ChapterIII.SamuelThresholdPrefix

/-! # ANNS III.2.71–72. The comparison away from the exceptional divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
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

namespace Passage

variable (a₁ : Passage α β f I J ε) (W : Axes β ι)
include a₁ W

theorem ranks_away (h : IsUnit ε) : profile β J = profile α I :=
  profile_congr W (e := RingEquiv.ofBijective f (a₁.away h))
    a₁.scalar I (a₁.bijective_ideal h)

theorem order_away (a₀ : Threshold w I H k f ε (maximalIdeal B)) (o : MonomialOrder ι)
    (b₀ : AtLeast (profile α I) H)
    (h : IsUnit ε) (l : d ≤ k) (e : H d = 0) : J ≤ maximalIdeal B ^ (d+1) := by
  rw [← W.order_iff,a₁.ranks_away W h]
  exact (Threshold.origin a₀ o b₀ (.inr le_rfl) d l).symm.trans e

end Passage

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
