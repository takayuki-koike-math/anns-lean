module

public import Oka.HyperDerivedScalar
public import Oka.HyperAnalyticChange
public import Oka.ParameterAction

/-! Multiplication by a global section from the base, on complexes and their analytic hyperdirect images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 104000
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
variable {d : T ⟶ W} {w : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (s : IsPullback j g f k)
variable (M : SheafOfModules.{0} X.R)
variable (z : Coeff Y.R ⊤)

def multiplyTerms (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (z : Coeff Y.R ⊤) : K ⟶ K :=
  termScalar (fun M => Parameter.times X.T M (Transfer.pull f.lift.σ ⊤ z))
    (Parameter.natural X.T _ ) K

theorem multiplyTerms_f (i : ℤ) :
    (multiplyTerms f K z).hom.f i = Parameter.times X.T (K.obj.X i) (Transfer.pull f.lift.σ ⊤ z) :=
  rfl

@[reassoc]
theorem multiplyTerms_natural (u : K ⟶ L) :
    multiplyTerms f K z ≫ u = u ≫ multiplyTerms f L z :=
  termScalar_natural _ (Parameter.natural X.T _) u

theorem image_multiply (n : ℤ) :
    (directCoh f.lift.σ n).map (multiplyTerms f K z) =
      Parameter.times Y.T (originalGroup f K n) z :=
  scalar_derivedH (Transfer.direct f.lift.σ)
    (fun M => Parameter.times X.T M (Transfer.pull f.lift.σ ⊤ z)) (Parameter.natural X.T _)
    (fun N => Parameter.times Y.T N z) (Parameter.natural Y.T z)
    (fun M => Parameter.push_times f.lift M z) K n
end Oka.Grauert.AnalyticSpace.Cohomology
