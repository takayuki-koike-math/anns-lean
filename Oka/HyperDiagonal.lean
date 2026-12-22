module

public import Oka.HyperInduction

/-! Degreewise tests that are stable at the middle of an exact sequence require only the single diagonal i + q = n. -/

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

structure ExactMiddle (P : D → Prop) : Prop where
  zero : ∀ {A : D}, IsZero A → P A
  of_iso : ∀ {A B : D}, (A ≅ B) → P B → P A
  exact : ∀ (S : ShortComplex D), S.Exact → P S.X₁ → P S.X₃ → P S.X₂

theorem ExactMiddle.triangle (s : ExactMiddle P) (T : Triangle (DerivedCategory.Plus C)) (hT : T ∈ distTriang _) (n : ℤ)
    (b : P ((derivedH F n).obj T.obj₁))
    (c : P ((derivedH F n).obj T.obj₃)) :
    P ((derivedH F n).obj T.obj₂) :=
  s.exact _ (exact₂ F T hT n).exact b c

theorem ExactMiddle.in_range (s : ExactMiddle P) (m : ℕ) (M : DerivedCategory.Plus C) (a n : ℤ) [M.IsGE a]
    (u : n < a + m) (h : ∀ i : ℤ, a ≤ i → i ≤ n → P ((F.rightDerived (n-i).toNat).obj (coh M i))) :
    P ((derivedH F n).obj M) := by
  induction m generalizing M a with
  | zero => exact s.zero (below F M a n (by omega))
  | succ m ih =>
    by_cases e : a ≤ n
    · refine s.triangle F (cut M a) (distinguished M a) n ?_ ?_
      · obtain ⟨v⟩ := layer M a
        exact s.of_iso ((derivedH F n).mapIso v ≪≫ singleNonnegative F (coh M a) a n e)
          (h a le_rfl e)
      · let _ := cut_ge M a
        refine ih (cut M a).obj₃ (a+1) (by omega) ?_
        intro i l b
        exact s.of_iso ((F.rightDerived (n-i).toNat).mapIso (rightIso M a i (by omega)).symm)
          (h i (by omega) b)
    · exact s.zero (below F M a n (lt_of_not_ge e))

theorem ExactMiddle.diagonal (s : ExactMiddle P) (M : DerivedCategory.Plus C) (a n : ℤ) [M.IsGE a]
    (h : ∀ i : ℤ, a ≤ i → i ≤ n → P ((F.rightDerived (n-i).toNat).obj (coh M i))) : P ((derivedH F n).obj M) :=
  s.in_range F ((n-a).toNat+1) M a n (by omega) h

theorem ExactMiddle.detect (s : ExactMiddle P) (M : DerivedCategory.Plus C) (a n : ℤ) [M.IsGE a]
    (e : ¬ P ((derivedH F n).obj M)) :
    ∃ i : ℤ, a ≤ i ∧ i ≤ n ∧ ¬ P ((F.rightDerived (n-i).toNat).obj (coh M i)) := by
  by_contra! h
  exact e (s.diagonal F M a n h)
end Oka.Grauert.Hyper
