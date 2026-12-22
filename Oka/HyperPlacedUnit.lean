module

public import Oka.HyperPlacedIso
public import Oka.HyperBackUnit

/-! Compatibility of the ordinary pullback unit on a placed coefficient with the degreewise unit on the actual complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 91700
open DerivedCategory
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} (σ : Ringed.Arrow R S f)
variable {K L : CochainComplex.Plus (SheafOfModules.{0} S)}
attribute [local instance] back_additive
variable (M : SheafOfModules.{0} S) (i : ℤ)

theorem cochainUnit_place :
    cochainUnit σ ((place _ i).obj M) =
      placedMap (direct σ) (Ringed.unit σ M) i ≫
        (direct σ).mapCochainComplexPlus.map (mapPlaced (Ringed.back σ) i M).hom := by
  apply place_ext i
  change Ringed.unit σ (((place _ i).obj M).obj.X i) =
    (placedMap (direct σ) (Ringed.unit σ M) i).hom.f i ≫
      (direct σ).map ((mapPlaced (Ringed.back σ) i M).hom.hom.f i)
  erw [placedMap_f,mapPlaced_hom,assoc,assoc,← (direct σ).map_comp,
    Iso.inv_hom_id_assoc,Ringed.unit_natural,← assoc,Iso.hom_inv_id,id_comp]
end Oka.Grauert.Hyper.Exchange
