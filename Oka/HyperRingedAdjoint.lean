module

public import Oka.HyperBackUnit

/-! The adjoint cohomology comparison on ringed spaces, natural on complexes and compatible with the cohomology of shifted arrows. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 141000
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
variable {U V : CochainComplex.Plus (SheafOfModules.{0} R')}
variable (u : K ⟶ (direct η).mapCochainComplexPlus.obj U)
variable (v : L ⟶ (direct η).mapCochainComplexPlus.obj V)

def ringedAdjoint (n : ℤ) :
    (Ringed.back κ).obj ((derivedH (direct σ) n).obj (Plus.Q.obj K)) ⟶
      (derivedH (direct τ) n).obj (Plus.Q.obj U) :=
  Ringed.adjoint κ (ringedExchange sq u n)

@[reassoc]
theorem ringedAdjoint_natural (n : ℤ) (a : K ⟶ L) (b : U ⟶ V)
    (h : a ≫ v = u ≫ (direct η).mapCochainComplexPlus.map b) :
    (Ringed.back κ).map ((derivedH (direct σ) n).map (Plus.Q.map a)) ≫
        ringedAdjoint sq v n =
      ringedAdjoint sq u n ≫ (derivedH (direct τ) n).map (Plus.Q.map b) :=
  Ringed.adjoint_natural κ _ _ _ _ (act_natural (directSquare sq) u v n a b h)

@[reassoc]
theorem ringedAdjoint_link {r : ℤ} (n m : ℤ) (e : r+n=m)
    (a : K ⟶ L⟦r⟧) (b : U ⟶ V⟦r⟧)
    (h : a ≫ v⟦r⟧' = u ≫ ShiftedHom.map b (direct η).mapCochainComplexPlus) :
    (Ringed.back κ).map (derivedLink (direct σ) (ShiftedHom.map a Plus.Q) n m e) ≫
        ringedAdjoint sq v m =
      ringedAdjoint sq u n ≫ derivedLink (direct τ) (ShiftedHom.map b Plus.Q) n m e :=
  Ringed.adjoint_natural κ _ _ _ _ (act_link (directSquare sq) u v n m e a b h)
end Oka.Grauert.Hyper.Exchange
