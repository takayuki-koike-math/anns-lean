module

public import Oka.HyperExactComposite
public import Oka.HyperDirectEvaluation
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-! Leray on every open set as an isomorphism of functors on the bounded-below derived category, with the correct scalar action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 137000
universe w w' w'' w'''
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} (σ : Arrow R S f)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (V : Opens Y)
variable [HasDerivedCategory.{w''} (ModuleCat.{0} (Coeff S V))]
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w'''} (ModuleCat.{0} (Coeff R (pre f V)))]

def leray :
    (ev R (pre f V)).rightDerivedFunctorPlus ⋙
        (ModuleCat.restrictScalars.{0} (pull σ V)).rightDerivedFunctorPlus ≅
      (direct σ).rightDerivedFunctorPlus ⋙ (ev S V).rightDerivedFunctorPlus := by
  let _ := restrict_exact (pull σ V)
  exact (postExact (ev R (pre f V)) (ModuleCat.restrictScalars.{0} (pull σ V))).symm ≪≫
    directEvaluation σ V

theorem shift_via {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ] [HasShift B ℤ]
    {P Q T : A ⥤ B} [P.CommShift ℤ] [Q.CommShift ℤ] [T.CommShift ℤ]
    (e : P ≅ Q) (d : P ≅ T) (_he : e.hom.CommShift ℤ) (_hd : d.hom.CommShift ℤ) :
    (e.inv ≫ d.hom).CommShift ℤ := by infer_instance

instance leray_shift : (leray σ V).hom.CommShift ℤ := by
  let _ := restrict_exact (pull σ V)
  exact shift_via _ _ (postExact_shift (ev R (pre f V))
    (ModuleCat.restrictScalars.{0} (pull σ V))) (directEvaluation_shift σ V)

def lerayH (n : ℤ) :
    derivedH (ev R (pre f V)) n ⋙ ModuleCat.restrictScalars.{0} (pull σ V) ≅
      (direct σ).rightDerivedFunctorPlus ⋙ derivedH (ev S V) n := by
  let _ := restrict_exact (pull σ V)
  exact (postExactH (ev R (pre f V)) (ModuleCat.restrictScalars.{0} (pull σ V)) n).symm ≪≫
    Functor.isoWhiskerRight (directEvaluation σ V)
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} (Coeff S V)) n)
end Oka.Grauert.Hyper
