module

public import Oka.HyperStrictNaturality
public import Oka.HyperDirectComposition
public import Oka.HyperDirectLeft
public import Oka.BaseSquareZero

/-! The derived exchange isomorphism for the two composites in a commutative square of ringed spaces. No finiteness or flatness assumptions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 138000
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

def directSquare :
    direct η ⋙ direct σ ≅ direct τ ⋙ direct κ :=
  NatIso.ofComponents (fun M => BaseSquare.exchange sq M)
    (fun v => BaseSquare.forward_natural sq v)

def directExchange :
    (direct η).rightDerivedFunctorPlus ⋙ (direct σ).rightDerivedFunctorPlus ≅
      (direct τ).rightDerivedFunctorPlus ⋙ (direct κ).rightDerivedFunctorPlus :=
  exchangeIso (directSquare sq)

instance directExchange_shift : (directExchange sq).hom.CommShift ℤ :=
  exchangeIso_shift (directSquare sq)

variable {K : CochainComplex.Plus (SheafOfModules.{0} R)}
variable {U : CochainComplex.Plus (SheafOfModules.{0} R')}
variable (u : K ⟶ (direct η).mapCochainComplexPlus.obj U)

def ringedExchange (n : ℤ) :
    (derivedH (direct σ) n).obj (Plus.Q.obj K) ⟶
      push κ ((derivedH (direct τ) n).obj (Plus.Q.obj U)) :=
  act (directSquare sq) u n
end Oka.Grauert.Hyper.Exchange
