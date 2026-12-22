module

public import ANNS.ChapterIII.SamuelHorizontalAdjust

/-! # ANNS III.2.71–72. Divisibility through any finite range while keeping the constant row -/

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

namespace Transport

variable (v₀ : ∀ i j, T.act i (G j) = 0) (h : Preserves T J)
include v₀ h

theorem extend_rows (a : g ∈ pool G)
    (e : ∀ t : Multiset ι, t.card ≤ n → g t ∈ J) (S : Finset (Cut ι (n+1))) :
    ∃ y ∈ pool G, (∀ t : Multiset ι, t.card ≤ n → y t = g t) ∧
      ∀ t ∈ S, y t.val ∈ J := by
  induction S using Finset.induction_on with
  | empty => exact ⟨g,a,fun _ _ => rfl,by simp⟩
  | @insert s S hs ih =>
    obtain ⟨x,b,d,l⟩ := ih
    have q (t : Multiset ι) (r : t.card ≤ n) : x t ∈ J := d t r ▸ e t r
    by_cases c : s.val.card ≤ n
    · refine ⟨x,b,d,fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact q _ c
      exact l t ht
    have f := s.property
    obtain ⟨y,p,u,j⟩ := adjust v₀ h b (s := s.val) (fun t ht => q _ (by omega))
    refine ⟨y,p,?_,?_⟩
    · intro t ht
      exact (j t (by omega) (fun v => c (v ▸ ht))).trans (d t ht)
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact u
    rw [j t.val (by have := t.property; omega)
      (fun r => hs (Subtype.ext r ▸ ht))]
    exact l t ht

theorem finite_rows [Fintype ι] (a : g ∈ pool G) (e : g 0 ∈ J) (n : ℕ) :
    ∃ y ∈ pool G, y 0 = g 0 ∧ ∀ t : Multiset ι, t.card ≤ n → y t ∈ J := by
  induction n with
  | zero =>
    refine ⟨g,a,rfl,fun t ht => ?_⟩
    rwa [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  | succ n ih =>
    obtain ⟨x,b,d,l⟩ := ih
    obtain ⟨y,p,u,j⟩ := extend_rows v₀ h b l Finset.univ
    exact ⟨y,p,(u 0 (by simp)).trans d,fun t ht => j ⟨t,ht⟩ (Finset.mem_univ _)⟩

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
