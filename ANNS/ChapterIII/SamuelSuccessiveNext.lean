module

public import ANNS.ChapterIII.SamuelEliminateAdvance

/-! # ANNS III.2.71–72. Moving between consecutive leading indices in a finite degree range -/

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
variable {o : MonomialOrder ι} {l l₁ l₂ : σ} {g₀ : Multiset ι → B}

theorem key_zero_le (o : MonomialOrder ι) (t : Multiset ι) :
    key o 0 ≤ key o t := by
  by_contra! h
  have e := key_degree o h
  rw [Multiset.card_zero] at e
  rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e)] at h
  exact (lt_irrefl _ h)

theorem pool_from_zero (o : MonomialOrder ι) (p : σ → Multiset ι) (G : σ → Multiset ι → B) :
    pool G ≤ fromRow o p G 0 :=
  shift_mono G fun _ _ _ => key_zero_le _ _

theorem later_from (G : σ → Multiset ι → B) (p : σ → Multiset ι)
    (q : ∀ u, key o s < key o u → key o t ≤ key o u) :
    later o p G s ≤ fromRow o p G t :=
  shift_mono G fun _ _ h => q _ h

theorem next_row [Fintype ι] (o : MonomialOrder ι)
    (a : t.card ≤ d) (h : key o s < key o t) :
    ∃ v : Cut ι d, key o s < key o v.val ∧
      ∀ u, key o s < key o u → key o v.val ≤ key o u := by
  let T := {u : Cut ι d | key o s < key o u.val}
  obtain ⟨v,hv,q⟩ := exists_min_image T (fun i => key o i.val) (toFinite _) ⟨⟨t,a⟩,h⟩
  refine ⟨v,hv,fun u hu => ?_⟩
  by_contra! e
  exact e.not_ge (q ⟨u,(key_degree o e).trans v.property⟩ hu)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
