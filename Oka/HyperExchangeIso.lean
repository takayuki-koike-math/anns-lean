module

public import Oka.HyperComparisonUnit

/-! Exchange of two composite right derived functors, compatible with shifts and with the two successive units on cochains. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' v₁ u₁ v₂ u₂ w w' w₁ w₂
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {S : Type u₁} [Category.{v₁} S] [Abelian S]
variable {T : Type u₂} [Category.{v₂} T] [Abelian T]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
variable [HasDerivedCategory.{w₁} S] [HasDerivedCategory.{w₂} T]
variable [EnoughInjectives C] [EnoughInjectives S] [EnoughInjectives T]
variable {J : S ⥤ T} {F : T ⥤ D} {G : S ⥤ C} {P : C ⥤ D}
variable [J.Additive] [F.Additive] [G.Additive] [P.Additive]
variable [IsIso (Hyper.comparison J F)] [IsIso (Hyper.comparison G P)]
open DerivedCategory
variable (z : J ⋙ F ≅ G ⋙ P)

def exchangeIso :
    J.rightDerivedFunctorPlus ⋙ F.rightDerivedFunctorPlus ≅
      G.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus :=
  (asIso (Hyper.comparison J F)).symm ≪≫ derivedIso z ≪≫ asIso (Hyper.comparison G P)

theorem iso_comp_shift {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ] [HasShift B ℤ]
    {H₁ H₂ H₃ H₄ : A ⥤ B} [H₁.CommShift ℤ] [H₂.CommShift ℤ]
    [H₃.CommShift ℤ] [H₄.CommShift ℤ] {a : H₁ ≅ H₂} {b : H₁ ≅ H₃} {c : H₃ ≅ H₄}
    (s : a.hom.CommShift ℤ) (t : b.hom.CommShift ℤ) (l : c.hom.CommShift ℤ) :
    (a.symm ≪≫ b ≪≫ c).hom.CommShift ℤ := by
  change (a.inv ≫ b.hom ≫ c.hom).CommShift ℤ
  infer_instance

instance exchangeIso_shift : (exchangeIso z).hom.CommShift ℤ :=
  iso_comp_shift (a := asIso (Hyper.comparison J F)) (b := derivedIso z)
    (c := asIso (Hyper.comparison G P)) (comparison_shift J F)
    (derivedIso_shift z) (comparison_shift G P)

@[reassoc]
theorem exchange_unit (K : CochainComplex.Plus S) :
    F.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
        F.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlusUnit.app K) ≫
          (exchangeIso z).hom.app (Plus.Q.obj K) =
      Plus.Q.map (z.hom.mapCochainComplexPlus.app K) ≫
        P.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj K) ≫
          P.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnit.app K) := by
  change _ ≫ _ ≫ (inv (Hyper.comparison J F)).app (Plus.Q.obj K) ≫
    z.hom.rightDerivedFunctorPlus.app (Plus.Q.obj K) ≫
      (Hyper.comparison G P).app (Plus.Q.obj K) = _
  rw [comparison_inv_assoc,NatTrans.rightDerivedFunctorPlus_fac_app_assoc,comparison_unit]
end Oka.Grauert.Hyper.Exchange
