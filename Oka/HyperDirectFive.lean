module

public import Oka.HyperGrothendieckFive
public import Oka.HyperDirectSequence

/-! The low-degree Leray exact sequence for two morphisms of ringed spaces, without a splitting assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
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
variable (M : SheafOfModules.{0} R)

def directD₂ :
    push η (((direct σ).rightDerived 1).obj M) ⟶ ((direct η).rightDerived 2).obj (push σ M) :=
  transgression (direct σ) (direct η) M (directZero σ) (directZero η)

def directFive :
    FiveTerms (((direct η).rightDerived 1).obj (push σ M))
      (((direct (Ringed.compose σ η)).rightDerived 1).obj M)
      (push η (((direct σ).rightDerived 1).obj M)) (((direct η).rightDerived 2).obj (push σ M))
      (((direct (Ringed.compose σ η)).rightDerived 2).obj M) (directD₂ σ η M) :=
  grothendieckFive (direct σ) (direct η) M (directZero σ) (directZero η)
    (directComposition σ η)

theorem direct_short_exact (h : IsZero (((direct η).rightDerived 2).obj (push σ M))) :
    (directFive σ η M).left.ShortExact :=
  (directFive σ η M).short (h.eq_of_tgt _ _)
end Oka.Grauert.Hyper
