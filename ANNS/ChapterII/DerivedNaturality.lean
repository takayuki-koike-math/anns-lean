module

public import ANNS.ChapterII.DerivedConnecting

/-! # ANNS II.3.47–49. Naturality and all three exact pairs -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D) [F.Additive]

namespace Horseshoe

variable (S T : Row C) (φ : S.val ⟶ T.val) (n : ℕ)

def imageComparison : imageSequence F S ⟶ imageSequence F T :=
  (F.mapHomologicalComplex _).mapShortComplex.map (comparison (S := S) (T := T) φ)

theorem compare_left_map :
    (F.rightDerived n).map φ.τ₁ ≫ (compareLeft F T n).hom =
      (compareLeft F S n).hom ≫ HomologicalComplex.homologyMap (imageComparison F S T φ).τ₁ n :=
  definition_3_46_naturality F φ.τ₁ (left S) (left T)
    (comparison (S := S) (T := T) φ).τ₁ (comparison_left (S := S) (T := T) φ) n

theorem compare_right_map :
    (F.rightDerived n).map φ.τ₃ ≫ (compareRight F T n).hom =
      (compareRight F S n).hom ≫ HomologicalComplex.homologyMap (imageComparison F S T φ).τ₃ n :=
  definition_3_46_naturality F φ.τ₃ (right S) (right T)
    (comparison (S := S) (T := T) φ).τ₃ (comparison_right (S := S) (T := T) φ) n

theorem boundary_natural :
    boundary F S n ≫ (F.rightDerived (n+1)).map φ.τ₁ =
      (F.rightDerived n).map φ.τ₃ ≫ boundary F T n := by
  rw [← cancel_mono (compareLeft F T (n+1)).hom, Category.assoc, compare_left_map F S T φ,
    ← Category.assoc, compare_boundary, Category.assoc,
    HomologicalComplex.HomologySequence.δ_naturality (imageComparison F S T φ)
      (image_shortExact S F) (image_shortExact T F) n (n+1) rfl,
    Category.assoc ((F.rightDerived n).map φ.τ₃), compare_boundary,
    ← Category.assoc, ← Category.assoc, compare_right_map F S T φ]

end Horseshoe

variable {S T : ShortComplex C} (hs : S.ShortExact) (ht : T.ShortExact)

def derivedBoundary (n : ℕ) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n+1)).obj S.X₁ :=
  Horseshoe.boundary F ⟨S,hs⟩ n

theorem proposition_3_47_iii_naturality (φ : S ⟶ T) (n : ℕ) :
    derivedBoundary F hs n ≫ (F.rightDerived (n+1)).map φ.τ₁ =
      (F.rightDerived n).map φ.τ₃ ≫ derivedBoundary F ht n :=
  Horseshoe.boundary_natural F ⟨S,hs⟩ ⟨T,ht⟩ φ n

theorem proposition_3_47_iii (n : ℕ) :
    ExactPair ((F.rightDerived n).map S.f) ((F.rightDerived n).map S.g) ∧
    ExactPair ((F.rightDerived n).map S.g) (derivedBoundary F hs n) ∧
    ExactPair (derivedBoundary F hs n) ((F.rightDerived (n+1)).map S.f) :=
  ⟨Horseshoe.exact_middle F ⟨S,hs⟩ n, Horseshoe.exact_right F ⟨S,hs⟩ n,
    Horseshoe.exact_left F ⟨S,hs⟩ n⟩

end ANNS.ChapterII
