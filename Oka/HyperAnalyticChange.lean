module

public import Oka.HyperChangedSequence
public import Oka.HyperRingedChange
public import Oka.AnalyticSpaceBaseSquare

/-! The canonical base change map for the actual analytic hyperdirect image, with ordinary termwise pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 116000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
variable (s : IsPullback j g f k)

abbrev originalGroup (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :=
  (Exchange.directCoh f.lift.σ n).obj K

def hyperChange (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    (pull k).obj (originalGroup f K n) ⟶ pushGroup j g K n :=
  Exchange.baseChange (commutes s.w) K n

@[reassoc]
theorem hyperChange_natural (a : K ⟶ L) (n : ℤ) :
    (pull k).map ((Exchange.directCoh f.lift.σ n).map a) ≫ hyperChange s L n =
      hyperChange s K n ≫
        (Exchange.directCoh g.lift.σ n).map ((pull j).mapCochainComplexPlus.map a) :=
  Exchange.baseChange_natural (commutes s.w) a n

def hyperChangeFunctor (n : ℤ) :
    Exchange.directCoh f.lift.σ n ⋙ pull k ⟶
      (pull j).mapCochainComplexPlus ⋙ Exchange.directCoh g.lift.σ n :=
  Exchange.baseChangeTransformation (commutes s.w) n
end Oka.Grauert.AnalyticSpace.Cohomology
