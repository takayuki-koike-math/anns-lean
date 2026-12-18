module

public import Oka.HyperRingedExchange
public import Oka.RingedBackAdjunction

/-! The adjunction unit on ordinary termwise pullback, functorial in the bounded-below complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 114000
open DerivedCategory
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} (σ : Ringed.Arrow R S f)
variable {K L : CochainComplex.Plus (SheafOfModules.{0} S)}

theorem back_additive : (Ringed.back σ).Additive :=
  let _ := preservesBinaryBiproducts_of_preservesBinaryCoproducts (Ringed.back σ)
  (Ringed.back σ).additive_of_preservesBinaryBiproducts

attribute [local instance] back_additive

abbrev ordinaryBack (K : CochainComplex.Plus (SheafOfModules.{0} S)) :=
  (Ringed.back σ).mapCochainComplexPlus.obj K

def cochainUnit (K : CochainComplex.Plus (SheafOfModules.{0} S)) :
    K ⟶ (direct σ).mapCochainComplexPlus.obj (ordinaryBack σ K) :=
  ObjectProperty.homMk (HomologicalComplex.Hom.mk
    (fun i => Ringed.unit σ (K.obj.X i)) (fun i j _ => Ringed.unit_natural σ (K.obj.d i j)))

theorem cochainUnit_f (K : CochainComplex.Plus (SheafOfModules.{0} S)) (i : ℤ) :
    (cochainUnit σ K).hom.f i = Ringed.unit σ (K.obj.X i) := rfl

@[reassoc]
theorem cochainUnit_natural (u : K ⟶ L) :
    u ≫ cochainUnit σ L = cochainUnit σ K ≫
      (direct σ).mapCochainComplexPlus.map ((Ringed.back σ).mapCochainComplexPlus.map u) := by
  apply ObjectProperty.hom_ext
  ext i : 1
  exact (Ringed.unit_natural σ (u.hom.f i)).symm
end Oka.Grauert.Hyper.Exchange
