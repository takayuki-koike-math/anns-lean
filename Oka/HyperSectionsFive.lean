module

public import Oka.HyperGrothendieckFive
public import Oka.HyperSectionsSequence

/-! Leray's five-term sequence for sections over an arbitrary open set of the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 131000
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
variable (M : SheafOfModules.{0} R)

abbrev overInverse (n : ℕ) :=
  (ModuleCat.restrictScalars.{0} (pull σ V)).obj ((derived R (pre f V) n).obj M)

def sectionsD₂ :
    (ev S V).obj (((direct σ).rightDerived 1).obj M) ⟶ (derived S V 2).obj (push σ M) :=
  transgression (direct σ) (ev S V) M (directZero σ) (ev S V).rightDerivedZeroIsoSelf

def sectionsFive :
    FiveTerms ((derived S V 1).obj (push σ M))
      (overInverse σ V M 1)
      ((ev S V).obj (((direct σ).rightDerived 1).obj M)) ((derived S V 2).obj (push σ M))
      (overInverse σ V M 2) (sectionsD₂ σ V M) :=
  (Pages.five (lerayLimit σ V M 1) (lerayLimit σ V M 2)
    (first_quadrant (direct σ) (ev S V) M 2 (-2) 2 le_rfl (by decide))
    (first_quadrant (direct σ) (ev S V) M 2 4 (-1) le_rfl (by decide))).transport
      (horizontal (direct σ) (ev S V) M (directZero σ) 1) (Iso.refl _)
      (vertical (direct σ) (ev S V) M (ev S V).rightDerivedZeroIsoSelf 1)
      (horizontal (direct σ) (ev S V) M (directZero σ) 2) (Iso.refl _)
end Oka.Grauert.Hyper
