module

public import Oka.HyperFibreIsomorphism

/-! The residue of the actual direct image over any good base computes the original fibre group. No concentration of the E₂ page is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 135000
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
variable (s : IsPullback j g f k) (z : Z)
variable (h : ∀ z, ComplexOn f K k z)

include t h

def ComplexOn.specialize (n : ℤ) :
    (residueFunctor z).obj (pushGroup j g K n) ≅ fibreGroup f K (k.base z) n :=
  regularSpecialize (changed_terms t s) (ComplexOn.square t h s z) n ≪≫
    (fibreTransport s z t.proper t.coherent n).symm

include s in
theorem ComplexOn.rank (n : ℤ) :
    fibreRank (pushGroup j g K n) z = fibreSize f K (k.base z) n :=
  (ComplexOn.specialize t s z h n).toLinearEquiv.finrank_eq

include s in
theorem ComplexOn.locally_constant (n : ℤ) :
    IsLocallyConstant (fun w => fibreSize f K (k.base w) n) := by
  have e : (fun w => fibreSize f K (k.base w) n) = fibreRank (pushGroup j g K n) :=
    funext fun z => (ComplexOn.rank t s z h n).symm
  rw [e]
  exact ((ComplexOn.on_base t h s).1 n).locally_constant

include s in
theorem ComplexOn.constant [PreconnectedSpace Z] (w : Z) :
    fibreSize f K (k.base w) = fibreSize f K (k.base z) :=
  funext fun n => (ComplexOn.locally_constant t s h n).apply_eq_of_preconnectedSpace w z
end Oka.Grauert.AnalyticSpace.Cohomology
