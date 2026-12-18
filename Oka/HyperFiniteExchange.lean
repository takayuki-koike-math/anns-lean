module

public import Oka.HyperAnalyticChange
public import Oka.HyperExactExchange
public import Oka.ExactPush

/-! The base change map for finite vertical arrows is adjoint to the map induced by the cochain unit, followed by canonical finite exchange. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 108000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (s : IsPullback j g f k)
variable (a' : FiniteOver j.base) (b' : FiniteOver k.base)
attribute [local instance] Hyper.direct_comparison Hyper.direct_left

abbrev vertical (j : W ⟶ X) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) :=
  (Transfer.direct j.lift.σ).mapCochainComplexPlus.obj (changed j K)

abbrev restrictTerms (j : W ⟶ X) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) :
    K ⟶ vertical j K :=
  cochainUnit j.lift.σ K

def finiteExchange (s : IsPullback j g f k)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (a' : FiniteOver j.base) (b' : FiniteOver k.base) (n : ℤ) :
    originalGroup f (vertical j K) n ≅ push k.lift.σ (pushGroup j g K n) :=
  let _ := Transfer.preserves_homology j.lift.σ a'
  let _ := Transfer.preserves_homology k.lift.σ b'
  exchangeExactIso (directSquare (commutes s.w)) (changed j K) n

include a' b' in
@[reassoc]
theorem finiteExchange_formula (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    (directCoh f.lift.σ n).map (restrictTerms j K) ≫ (finiteExchange s K a' b' n).hom =
      Ringed.unit k.lift.σ (originalGroup f K n) ≫
        (Transfer.direct k.lift.σ).map (hyperChange s K n) :=
  (act_factor (directSquare (commutes s.w)) (restrictTerms j K) n).trans
    (Ringed.triangle k.lift.σ _).symm
end Oka.Grauert.AnalyticSpace.Cohomology
