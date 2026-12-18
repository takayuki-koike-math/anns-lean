module

public import Oka.HyperShiftedPlacement
public import Oka.HyperBackUnit

/-! The degreewise adjunction unit respects arbitrary shifted morphisms before localization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 123000
open DerivedCategory
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} (σ : Ringed.Arrow R S f)
variable {K L : CochainComplex.Plus (SheafOfModules.{0} S)}
attribute [local instance] back_additive
variable {r : ℤ} (a : K ⟶ L⟦r⟧)

theorem cochainUnit_shift :
    a ≫ (cochainUnit σ L)⟦r⟧' = cochainUnit σ K ≫ ShiftedHom.map
      (ShiftedHom.map a (Ringed.back σ).mapCochainComplexPlus) (direct σ).mapCochainComplexPlus := by
  let H := CochainComplex.Plus.ι (SheafOfModules.{0} S)
  apply H.map_injective
  apply (cancel_mono ((H.commShiftIso r).hom.app
    ((direct σ).mapCochainComplexPlus.obj (ordinaryBack σ L)))).mp
  rw [H.map_comp,H.map_comp,assoc,assoc,H.commShiftIso_hom_naturality,← assoc]
  change ShiftedHom.map a H ≫ (H.map (cochainUnit σ L))⟦r⟧' =
    H.map (cochainUnit σ K) ≫ ShiftedHom.map (ShiftedHom.map
      (ShiftedHom.map a (Ringed.back σ).mapCochainComplexPlus) (direct σ).mapCochainComplexPlus) H
  dsimp only [H]
  ext n : 1
  rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f,map_shift_f,map_shift_f]
  exact (Ringed.unit_natural σ ((ShiftedHom.map a H).f n)).symm
end Oka.Grauert.Hyper.Exchange
