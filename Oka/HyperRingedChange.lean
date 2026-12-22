module

public import Oka.HyperRingedAdjoint

/-! Natural base change maps for the cohomology of derived direct images of bounded-below complexes, using ordinary pullback termwise. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 106000
universe w w' w₁ w₂
open BaseSquare DerivedCategory
attribute [local instance] Hyper.direct_left Hyper.direct_comparison
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : BaseSquare.Commutes σ τ η κ)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable [HasDerivedCategory.{w₁} (SheafOfModules.{0} R')]
variable [HasDerivedCategory.{w₂} (SheafOfModules.{0} S')]
attribute [local instance] back_additive
variable {K L : CochainComplex.Plus (SheafOfModules.{0} R)}

abbrev directCoh (σ : Ringed.Arrow R S f) (n : ℤ) :
    CochainComplex.Plus (SheafOfModules.{0} R) ⥤ SheafOfModules.{0} S :=
  Plus.Q ⋙ derivedH (direct σ) n

def baseChange (K : CochainComplex.Plus (SheafOfModules.{0} R)) (n : ℤ) :
    (Ringed.back κ).obj ((directCoh σ n).obj K) ⟶
      (directCoh τ n).obj (ordinaryBack η K) :=
  ringedAdjoint sq (cochainUnit η K) n

@[reassoc]
theorem baseChange_natural (a : K ⟶ L) (n : ℤ) :
    (Ringed.back κ).map ((directCoh σ n).map a) ≫ baseChange sq L n =
      baseChange sq K n ≫ (directCoh τ n).map ((Ringed.back η).mapCochainComplexPlus.map a) :=
  ringedAdjoint_natural sq _ _ n _ _ (cochainUnit_natural η a)

def baseChangeTransformation (n : ℤ) :
    directCoh σ n ⋙ Ringed.back κ ⟶
      (Ringed.back η).mapCochainComplexPlus ⋙ directCoh τ n where
  app K := baseChange sq K n
  naturality _ _ u := baseChange_natural sq u n
end Oka.Grauert.Hyper.Exchange
