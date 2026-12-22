module

public import Oka.HyperFlasqueExact
public import Oka.HyperCompositeCriterion
public import Oka.RingedAnalyticCompose

/-! Derived direct image for a composite of arbitrary morphisms of ringed spaces, compatibly with shifts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 145000
universe w w' w''
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} (σ : Arrow R S f)
variable {Z : Type} [TopologicalSpace Z]
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {k : TopCat.of Y ⟶ TopCat.of Z} (η : Arrow S L k)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable [HasDerivedCategory.{w''} (SheafOfModules.{0} L)]

def directComp : direct σ ⋙ direct η ≅ direct (Ringed.compose σ η) :=
  Iso.refl _

theorem direct_comparison : IsIso (comparison (direct σ) (direct η)) :=
  comparison_of_computes _ _ (direct_computes η)
    (fun A _ => direct_flasque σ (Grauert.flasque A))

def directComposition :
    (direct (Ringed.compose σ η)).rightDerivedFunctorPlus ≅
      (direct σ).rightDerivedFunctorPlus ⋙ (direct η).rightDerivedFunctorPlus :=
  computesIso (direct σ) (direct η) (direct_computes η)
    (fun A _ => direct_flasque σ (Grauert.flasque A))

instance directComposition_shift : (directComposition σ η).hom.CommShift ℤ :=
  inferInstanceAs ((comparison (direct σ) (direct η)).CommShift ℤ)
end Oka.Grauert.Hyper
