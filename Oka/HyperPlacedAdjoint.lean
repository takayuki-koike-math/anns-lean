module

public import Oka.HyperGodementAgreement
public import Oka.HyperRingedAdjoint
public import Oka.SquareSheafDefinition

/-! Compatibility of the adjoint comparison with the coefficient-level sheaf base change map, without any properness or flatness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 111000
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
variable {M : SheafOfModules.{0} R} {N : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)

@[reassoc]
theorem placed_adjoint (q : ℕ) :
    (Ringed.back κ).map ((normalized σ d q).hom.app M) ≫ BaseSquare.sheafChange sq v d d' q =
      ringedAdjoint sq (placedMap (direct η) v 0) q ≫ (normalized τ d' q).hom.app N :=
  Ringed.adjoint_natural κ (placedSquare sq v q) _ _ _ (placed_agreement sq v d d' q).symm

theorem placed_adjoint_iso (q : ℕ) :
    IsIso (ringedAdjoint sq (placedMap (direct η) v 0) q) ↔
      IsIso (BaseSquare.sheafChange sq v d d' q) := by
  constructor
  · intro h
    exact IsIso.of_isIso_fac_left (placed_adjoint sq v d d' q)
  · intro h
    exact IsIso.of_isIso_fac_right (placed_adjoint sq v d d' q).symm
end Oka.Grauert.Hyper.Exchange
