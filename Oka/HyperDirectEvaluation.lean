module

public import Oka.HyperDirectComposition
public import Oka.HyperSections

/-! First form of derived Leray over every open of the base, with coefficients in its ring of sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 148000
universe w w' w''
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} (σ : Arrow R S f)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (V : Opens Y)
variable [HasDerivedCategory.{w''} (ModuleCat.{0} (Coeff S V))]
attribute [local instance] DerivedSections.additive

def directEvaluation :
    (direct σ ⋙ ev S V).rightDerivedFunctorPlus ≅
      (direct σ).rightDerivedFunctorPlus ⋙ (ev S V).rightDerivedFunctorPlus :=
  computesIso (direct σ) (ev S V) (ev_computes V)
    (fun A _ => direct_flasque σ (Grauert.flasque A))

instance directEvaluation_shift : (directEvaluation σ V).hom.CommShift ℤ :=
  inferInstanceAs ((comparison (direct σ) (ev S V)).CommShift ℤ)

def sectionComp :
    direct σ ⋙ ev S V ≅ ev R (pre f V) ⋙ ModuleCat.restrictScalars.{0} (pull σ V) :=
  Iso.refl _
end Oka.Grauert.Hyper
