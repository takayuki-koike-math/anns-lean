module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ANNS.ChapterII.ExactnessCriteria

/-! # ANNS II.3.46–48. Right derived functors and acyclic objects -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D) [F.Additive]

abbrev definition_3_46 (q : ℕ) : C ⥤ D := F.rightDerived q

def definition_3_46_resolution {A : C} (I : InjectiveResolution A) (q : ℕ) :
    (definition_3_46 F q).obj A ≅ ((F.mapHomologicalComplex _).obj I.cocomplex).homology q :=
  I.isoRightDerivedObj F q

def definition_3_46_independent {A : C} (I J : InjectiveResolution A) (q : ℕ) :
    ((F.mapHomologicalComplex _).obj I.cocomplex).homology q ≅
    ((F.mapHomologicalComplex _).obj J.cocomplex).homology q :=
  (I.isoRightDerivedObj F q).symm ≪≫ J.isoRightDerivedObj F q

theorem definition_3_46_naturality {A B : C} (f : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (q : ℕ) :
    (F.rightDerived q).map f ≫ (definition_3_46_resolution F J q).hom =
      (definition_3_46_resolution F I q).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map φ) q :=
  InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ hφ F q

def proposition_3_47_i [PreservesFiniteLimits F] : F.rightDerived 0 ≅ F :=
  F.rightDerivedZeroIsoSelf

theorem proposition_3_47_ii (A : C) [Injective A] (q : ℕ) (hq : 0 < q) :
    IsZero ((F.rightDerived q).obj A) := by
  cases q with
  | zero => exact (Nat.lt_irrefl _ hq).elim
  | succ k => exact F.isZero_rightDerived_obj_injective_succ k A

def definition_3_48 (A : C) : Prop := ∀ q : ℕ, 0 < q → IsZero ((F.rightDerived q).obj A)

theorem definition_3_48_injective (A : C) [Injective A] : definition_3_48 F A :=
  proposition_3_47_ii F A

end ANNS.ChapterII
