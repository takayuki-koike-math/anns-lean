module

public import ANNS.ChapterIII.SamuelTriRead

/-! # ANNS III.2.71–72. The leading coefficient after iterating corrected derivatives -/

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

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B}
variable {w : Transport β ι}
variable {L : List ι}

/-- Weighted order, with one unit of weight for each derivative index. -/
def Weight (J : Ideal B) (n : ℕ) (g : Multiset ι → B) : Prop :=
  ∀ s, g s ∈ J ^ (n - s.card)

namespace Transport

variable (w)

theorem next_mem {i : ι} (e : g (i ::ₘ s) ∈ J ^ k) (a : g s ∈ J ^ (k+1)) :
    w.act i g s ∈ J ^ k := by
  have t := (J ^ k).add_mem (w.first_order i g s a) e
  rwa [sub_add_cancel] at t

theorem triangular (l : List ι) (g : Multiset ι → B)
    (h : ∀ s : Multiset ι, s.card < l.length → g s ∈ J ^ (k + l.length - s.card)) :
    w.read l g - g (l : Multiset ι) ∈ J ^ k := by
  induction l generalizing g with
  | nil =>
    rw [read,Multiset.coe_nil,sub_self]
    exact Ideal.zero_mem _
  | cons i l ih =>
    have a : g (l : Multiset ι) ∈ J ^ (k+1) := by
      have t := h l (by simp)
      rwa [List.length_cons,Multiset.coe_card,
        show k + (l.length+1) - l.length = k+1 by omega] at t
    have b : ∀ s : Multiset ι, s.card < l.length →
        w.act i g s ∈ J ^ (k + l.length - s.card) := by
      intro s u
      apply w.next_mem
      · have t := h (i ::ₘ s) (by simp [u])
        rwa [Multiset.card_cons,List.length_cons,
          show k + (l.length+1) - (s.card+1) = k + l.length - s.card by omega] at t
      have t := h s (by simp; omega)
      rwa [List.length_cons,
        show k + (l.length+1) - s.card = k + l.length - s.card + 1 by omega] at t
    have t := (J ^ k).add_mem (ih _ b) (w.first_order i g l a)
    rw [sub_add_sub_cancel] at t
    exact t

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
