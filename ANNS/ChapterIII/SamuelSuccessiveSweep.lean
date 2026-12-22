module

public import ANNS.ChapterIII.SamuelSuccessiveEnd

/-! # ANNS III.2.71–72. Increasing the coefficient order through a finite range of rows -/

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

variable [Fintype ι]

theorem sweep (h : g ∈ approx (maximalIdeal B) (maximalIdeal B ^ n • pool G))
    (e : ∀ t : Multiset ι, t.card ≤ d → g t ∈ maximalIdeal B ^ (n+1)) :
    g ∈ maximalIdeal B ^ (n+1) • pool G ⊔ errorSpace (maximalIdeal B) d := by
  let T := {t : Cut ι d | g ∈ level G n (fromRow o p G t.val)}
  have a : T.Nonempty := by
    refine ⟨⟨0,by simp⟩,?_⟩
    exact approx_mono _ ((Submodule.smul_mono le_rfl (pool_from_zero o p G)).trans
      le_sup_left) h
  obtain ⟨s,hs,r⟩ := exists_max_image T (fun t => key o t.val) (toFinite _) a
  have q := a₀.advance hs (e _ s.property)
  apply a₀.tail_end _ q
  intro t ht
  by_contra! l
  obtain ⟨v,b,c⟩ := next_row o l ht
  exact b.not_ge (r v (level_mono G n (later_from G p c) q))

theorem sweep_weight (h : g ∈ approx (maximalIdeal B) (maximalIdeal B ^ n • pool G))
    (e : Weight (maximalIdeal B) (d+(n+1)) g) :
    g ∈ maximalIdeal B ^ (n+1) • pool G ⊔ errorSpace (maximalIdeal B) d := by
  exact a₀.sweep h fun t ht => Ideal.pow_le_pow_right (by omega) (e t)

end Prepared

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
