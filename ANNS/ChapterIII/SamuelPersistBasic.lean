module

public import ANNS.ChapterIII.SamuelUniformBound

/-! # ANNS III.2.71–72. The local order condition over the exceptional divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

/-- A local condition at a point of the exceptional divisor.
The jet bounds are for the original ideal, using its actual profile.
Only the order-two conclusion for the saturated ideal is asked for. -/
def PersistsHigh : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] {m k : ℕ}
    {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B} {I : Ideal A} {J : Ideal B}
    {ε : B} (w : Axes α (Fin m)) (_ : Axes β (Fin m)),
    Passage α β f I J ε → ¬ IsUnit ε →
    Window (Fin m) (profile α I) k → profile α I 1 = 0 →
    Threshold w I (profile α I) k f ε (maximalIdeal B) →
    J ≤ maximalIdeal B ^ 2

variable [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    {J : Ideal B} {ε : B} {H : ℕ → ℕ}

theorem PersistsHigh.apply (p₀ : PersistsHigh) (w : Axes α (Fin m)) (W : Axes β (Fin m))
    (a₀ : Passage α β f I J ε) (v₀ : Window (Fin m) H k) (u₀ : H 1 = 0)
    (e : profile α I = H)
    (t₀ : Threshold w I H k f ε (maximalIdeal B)) :
    J ≤ maximalIdeal B ^ 2 := by
  subst H
  by_cases q : IsUnit ε
  · exact a₀.order_away W t₀ MonomialOrder.lex le_rfl q v₀.positive u₀
  · exact p₀ w W a₀ q v₀ u₀ t₀

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
