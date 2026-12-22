module

public import ANNS.ChapterIII.SamuelSuccessiveNext

/-! # ANNS III.2.71–72. Stopping the elimination beyond the desired precision -/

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

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
variable {L M N : Submodule B (Multiset ι → B)}
variable {G : σ → Multiset ι → B} {C C₁ : σ → Multiset ι → Prop} {p : σ → Multiset ι}
variable [IsLocalRing B] {o : MonomialOrder ι} {l l₁ l₂ : σ} {g₀ : Multiset ι → B}
variable [Fintype σ]
namespace Prepared

variable (a₀ : Prepared o p G k)
include a₀

theorem tail_error (e : ∀ t, key o s < key o t → d < t.card) :
    later o p G s ≤ errorSpace (maximalIdeal B) d :=
  shift_le fun i t h => (a₀.weight i t).mono (e _ h).le

theorem tail_end (e : ∀ t, key o s < key o t → d < t.card)
    (h : g ∈ level G n (later o p G s)) :
    g ∈ maximalIdeal B ^ (n+1) • pool G ⊔ errorSpace (maximalIdeal B) d := by
  have l : maximalIdeal B ^ n • later o p G s ≤ errorSpace (maximalIdeal B) d :=
    Submodule.smul_le_right.trans (a₀.tail_error e)
  have q := approx_le _ _ d h
  exact sup_le (sup_le (l.trans le_sup_right) le_sup_left) le_sup_right q

end Prepared

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
