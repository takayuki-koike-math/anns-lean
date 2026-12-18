module

public import Oka.HyperPointEvaluation
public import Oka.HyperAnalyticChange
public import Oka.HyperFibreSequence

/-! Natural identification of the derived pushforward to a point with actual analytic hypercohomology, without coherence assumptions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 117000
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

abbrev analyticFunctor (X : AnalyticSpace) (n : ℤ) :
    CochainComplex.Plus (SheafOfModules.{0} X.R) ⥤ ModuleCat.{0} ℂ :=
  DerivedCategory.Plus.Q ⋙ groupFunctor X.scalars n

def pointPush (p : X ⟶ pt) (n : ℤ) :
    analyticFunctor X n ≅ directCoh p.lift.σ n ⋙ vectorStalk star :=
  Functor.isoWhiskerLeft DerivedCategory.Plus.Q
    (lerayLinear (σ := p.lift.σ) (d := X.scalars) (c := pt.scalars) p.constants n ≪≫
      Functor.isoWhiskerLeft (direct p.lift.σ).rightDerivedFunctorPlus (pointEvaluation n))

def pointGroup (p : X ⟶ pt)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    analyticGroup K n ≅ (vectorStalk star).obj (originalGroup p K n) :=
  (pointPush p n).app K

@[reassoc]
theorem pointGroup_natural (p : X ⟶ pt) (u : K ⟶ L) (n : ℤ) :
    (analyticFunctor X n).map u ≫ (pointGroup p L n).hom =
      (pointGroup p K n).hom ≫ (vectorStalk star).map ((directCoh p.lift.σ n).map u) :=
  (pointPush p n).hom.naturality u
end Oka.Grauert.AnalyticSpace.Cohomology
