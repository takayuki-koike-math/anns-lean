module

public import Oka.HyperPointPush
public import Oka.HyperComplexLayers

/-! Specialization to actual hypercohomology of the ordinary fibre restriction as a natural transformation of complexes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 149000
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
variable (f y)

abbrev fibreFunctor (n : ℤ) :
    CochainComplex.Plus (SheafOfModules.{0} X.R) ⥤ ModuleCat.{0} ℂ :=
  (pull (pullback.fst f (pointIn y))).mapCochainComplexPlus ⋙ analyticFunctor (fibreSpace f y) n

def hyperSpecialization (n : ℤ) :
    directCoh f.lift.σ n ⋙ residueFunctor y ⟶ fibreFunctor f y n :=
  Functor.whiskerLeft _ (residueToStalk y).hom ≫
    Functor.whiskerRight (hyperChangeFunctor (FibreProduct.canonical f (pointIn y)) n)
      (vectorStalk star) ≫
    Functor.whiskerLeft _ (pointPush (pullback.snd f (pointIn y)) n).inv

def hyperSpecialize (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    (residueFunctor y).obj (originalGroup f K n) ⟶ fibreGroup f K y n :=
  (hyperSpecialization f y n).app K

@[reassoc]
theorem hyperSpecialize_natural (u : K ⟶ L) (n : ℤ) :
    (residueFunctor y).map ((directCoh f.lift.σ n).map u) ≫ hyperSpecialize f y L n =
      hyperSpecialize f y K n ≫ (fibreFunctor f y n).map u :=
  (hyperSpecialization f y n).naturality u

variable {f y}

theorem hyperSpecialize_iso (n : ℤ)
    [IsIso (hyperChange (FibreProduct.canonical f (pointIn y)) K n)] :
    IsIso (hyperSpecialize f y K n) := by
  change IsIso ((residueToStalk y).hom.app (originalGroup f K n) ≫
    (vectorStalk star).map (hyperChange (FibreProduct.canonical f (pointIn y)) K n) ≫
      (pointGroup (pullback.snd f (pointIn y)) (fibreComplex f K y) n).inv)
  infer_instance

include t in
def regularSpecialize (h : y ∉ complexException f K) (n : ℤ) :
    (residueFunctor y).obj (originalGroup f K n) ≅ fibreGroup f K y n :=
  let _ := complex_change t (FibreProduct.canonical f (pointIn y)) (fun _ => h) n
  let _ := hyperSpecialize_iso (K := K) (f := f) (y := y) n
  asIso (hyperSpecialize f y K n)
end Oka.Grauert.AnalyticSpace.Cohomology
