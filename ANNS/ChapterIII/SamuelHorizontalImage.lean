module

public import ANNS.ChapterIII.SamuelHorizontalPool

/-! # ANNS III.2.71–72. Recovery of one entry modulo a preserved ideal from the constant row -/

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
variable {F : Submodule A (Multiset ι → A)}
variable {T : Transport β ι}

def Preserves (T : Transport β ι) (J : Ideal B) : Prop :=
  ∀ i, ∀ b ∈ J, T.dir i b ∈ J

namespace Transport

theorem diff_mem (h : Preserves T J) (a : g s ∈ J) (i : ι) :
    g (i ::ₘ s) - T.act i g s ∈ J := by
  rw [act,sub_sub_eq_add_sub,add_sub_add_left_eq_sub]
  exact Ideal.sub_mem _ (h i _ a) (Ideal.mul_mem_left _ _ a)

theorem through_image (v : ∀ i j, T.act i (G j) = 0) (h : Preserves T J)
    (a : g ∈ pool G) (e : ∀ t : Multiset ι, t.card < s.card → g t ∈ J) :
    ∃ y ∈ pool G, g s - y 0 ∈ J := by
  induction s using Multiset.induction_on generalizing g with
  | empty => exact ⟨g,a,by rw [sub_self]; exact Ideal.zero_mem _⟩
  | cons i s ih =>
    simp only [Multiset.card_cons] at e
    have q : ∀ t : Multiset ι, t.card < s.card → T.act i g t ∈ J := by
      intro t ht
      have u := diff_mem h (e t (by omega)) i
      exact (Submodule.sub_mem_iff_right _ (e (i ::ₘ t) (by rw [Multiset.card_cons]; omega))).mp u
    obtain ⟨y,w,l⟩ := ih (act_pool v a i) q
    refine ⟨y,w,?_⟩
    have b := Ideal.add_mem _ (diff_mem h (e s (Nat.lt_succ_self _)) i) l
    rwa [sub_add_sub_cancel] at b

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
