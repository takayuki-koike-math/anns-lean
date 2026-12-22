module

public import Oka.HyperGrothendieck
public import Oka.HyperLeray

/-! The spectral sequence of sections on an open set of the base, with explicit convergence to the cohomology on the inverse image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 135000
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
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R)) (M : SheafOfModules.{0} R)

abbrev sectionsSequence := compositeSequence (direct σ) (ev S V) K

def sectionsLimit (l : ℤ) [K.IsGE l] (n : ℤ) :
    Convergence (sectionsSequence σ V K) l n
      ((ModuleCat.restrictScalars.{0} (pull σ V)).obj
        ((derivedH (ev R (pre f V)) n).obj K)) :=
  let _ := lower_bound (direct σ) K l
  (convergence (ev S V) ((direct σ).rightDerivedFunctorPlus.obj K) l n).changeTarget
    ((lerayH σ V n).symm.app K)

abbrev leraySequence := grothendieck (direct σ) (ev S V) M

def lerayTerm (p q : ℕ) :
    ((leraySequence σ V M).page 2).X (p,q) ≅
      (derived S V p).obj (((direct σ).rightDerived q).obj M) :=
  grothendieckTerm _ _ _ p q

def lerayLimit (n : ℕ) :
    Convergence (leraySequence σ V M) 0 n
      ((ModuleCat.restrictScalars.{0} (pull σ V)).obj
        ((derived R (pre f V) n).obj M)) :=
  (sectionsLimit σ V ((DerivedCategory.Plus.singleFunctor (SheafOfModules.{0} R) 0).obj M)
    0 n).changeTarget ((ModuleCat.restrictScalars.{0} (pull σ V)).mapIso
      (singleIso (ev R (pre f V)) M n))
end Oka.Grauert.Hyper
