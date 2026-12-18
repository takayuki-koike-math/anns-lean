module

public import Oka.HyperGrothendieck
public import Oka.HyperDirectComposition

/-! Convergent Leray spectral sequences of a composite of arbitrary morphisms of ringed spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 143000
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
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R)) (M : SheafOfModules.{0} R)

abbrev relativeSequence := compositeSequence (direct σ) (direct η) K

def relativeTerm (p : ℕ) (q : ℤ) :
    ((relativeSequence σ η K).page 2).X (p,q) ≅
      ((direct η).rightDerived p).obj ((derivedH (direct σ) q).obj K) :=
  compositeTerm _ _ _ p q

def relativeLimit (l : ℤ) [K.IsGE l] (n : ℤ) :
    Convergence (relativeSequence σ η K) l n
      ((derivedH (direct (Ringed.compose σ η)) n).obj K) :=
  compositeLimit (direct σ) (direct η) K (directComposition σ η) l n

abbrev directSequence := grothendieck (direct σ) (direct η) M

def directTerm (p q : ℕ) :
    ((directSequence σ η M).page 2).X (p,q) ≅
      ((direct η).rightDerived p).obj (((direct σ).rightDerived q).obj M) :=
  grothendieckTerm _ _ _ p q

def directLimit (n : ℕ) :
    Convergence (directSequence σ η M) 0 n
      (((direct (Ringed.compose σ η)).rightDerived n).obj M) :=
  grothendieckLimit (direct σ) (direct η) M (directComposition σ η) n
end Oka.Grauert.Hyper
