module

public import Oka.HyperPlacedUnit
public import Oka.HyperPlacedAdjoint
public import Oka.HyperRingedChange
public import Oka.SquareSheafPull

/-! Base change on the actual termwise pullback of a placed complex. In degree q the square commutes with the normalization of both direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 102000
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
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable (M : SheafOfModules.{0} R)

theorem placed_actual (i n : ℤ) :
    baseChange sq ((place _ i).obj M) n =
      ringedAdjoint sq (placedMap (direct η) (Ringed.unit η M) i) n ≫
        (directCoh τ n).map (mapPlaced (Ringed.back η) i M).hom := by
  have e := ringedAdjoint_natural sq (placedMap (direct η) (Ringed.unit η M) i)
    (cochainUnit η ((place _ i).obj M)) n (𝟙 _) (mapPlaced (Ringed.back η) i M).hom
    (by rw [id_comp,cochainUnit_place])
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id,id_comp] at e
  exact e

def afterPlaced (τ : Ringed.Arrow R' S' g) (η : Ringed.Arrow R' R h) (q : ℕ) :
    (directCoh τ q).obj (ordinaryBack η ((place _ 0).obj M)) ≅
      ((direct τ).rightDerived q).obj ((Ringed.back η).obj M) :=
  (directCoh τ q).mapIso (mapPlaced (Ringed.back η) 0 M).symm ≪≫
    (normalized τ d' q).app ((Ringed.back η).obj M)

@[reassoc]
theorem placed_change (q : ℕ) :
    baseChange sq ((place _ 0).obj M) q ≫ (afterPlaced d' M τ η q).hom =
      (Ringed.back κ).map ((normalized σ d q).hom.app M) ≫ BaseSquare.pullChange sq d d' q M := by
  rw [placed_actual]
  change (_ ≫ (directCoh τ q).map _) ≫
    (directCoh τ q).map (mapPlaced (Ringed.back η) 0 M).inv ≫ _ = _
  erw [assoc,← (directCoh τ q).map_comp_assoc,Iso.hom_inv_id,
    CategoryTheory.Functor.map_id,id_comp]
  exact (placed_adjoint sq (Ringed.unit η M) d d' q).symm
end Oka.Grauert.Hyper.Exchange
