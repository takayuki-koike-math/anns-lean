module

public import Oka.HyperStable

/-! Degreewise transfer to a bounded-below derived functor from a finite range of ordinary derived functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable {P : D → Prop}

theorem Stable.in_range (s : Stable P) (m : ℕ) (M : DerivedCategory.Plus C) (a n : ℤ) [M.IsGE a]
    (u : n < a + m) (h : ∀ i : ℤ, a ≤ i → i ≤ n → ∀ q : ℕ, i + q ≤ n + 1 →
      P ((F.rightDerived q).obj (coh M i))) :
    P ((derivedH F n).obj M) := by
  induction m generalizing M a n with
  | zero => exact s.zero (below F M a n (by omega))
  | succ m ih =>
    by_cases e : a ≤ n
    · let _ := cut_ge M a
      have l (j : ℤ) (v : j ≤ n) : P ((derivedH F j).obj (cut M a).obj₃) := by
        refine ih (cut M a).obj₃ (a+1) j (by omega) ?_
        intro i l b q d
        exact s.of_iso ((F.rightDerived q).mapIso (rightIso M a i (by omega)).symm)
          (h i (by omega) (by omega) q (by omega))
      exact s.triangle F (cut M a) (distinguished M a) n (l _ (by omega))
        (s.layer F M a n e (h a le_rfl e _ (by omega))) (l n le_rfl)
        (s.layer F M a (n+1) (by omega) (h a le_rfl e _ (by omega)))
    · exact s.zero (below F M a n (lt_of_not_ge e))

theorem Stable.at_degree (s : Stable P) (M : DerivedCategory.Plus C) (a n : ℤ) [M.IsGE a]
    (h : ∀ i : ℤ, a ≤ i → i ≤ n → ∀ q : ℕ, i + q ≤ n + 1 →
      P ((F.rightDerived q).obj (coh M i))) : P ((derivedH F n).obj M) :=
  s.in_range F ((n-a).toNat + 1) M a n (by omega) h

theorem Stable.all (s : Stable P) (M : DerivedCategory.Plus C)
    (h : ∀ i : ℤ, ∀ q : ℕ, P ((F.rightDerived q).obj (coh M i))) (n : ℤ) :
    P ((derivedH F n).obj M) := by
  obtain ⟨a,k⟩ := M.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff M a).mp k
  exact s.at_degree F M a n (fun i _ _ q _ => h i q)
end Oka.Grauert.Hyper
