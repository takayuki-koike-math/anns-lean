module

public import Oka.HyperOneFibre

/-! The actual nonvanishing degrees form a constructible finite set valued function. A finite set of tests on a single fibre detects the zero derived object. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 111000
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

def fibreDegrees (f : X ⟶ Y)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (y : Y) :=
  {n | ¬ IsZero (fibreGroup f K y n)}

include t

theorem fibreDegrees_eq (y : Y) :
    fibreDegrees f K y = {n | fibreSize f K y n ≠ 0} :=
  Set.ext fun n => not_congr (fibre_size_zero t.proper t.coherent y n).symm

theorem fibreDegrees_stratified : Stratified Y (fibreDegrees f K) := by
  rw [show fibreDegrees f K = fun y => {n | fibreSize f K y n ≠ 0} from
    funext (fibreDegrees_eq t)]
  exact (fibre_stratified t).map (fun a => {n | a n ≠ 0})

theorem fibreDegrees_subset (y : Y) :
    fibreDegrees f K y ⊆ profileDegrees (Row.profile f K.obj y) := by
  obtain ⟨r,u⟩ := K.property
  intro n e
  by_contra h
  apply e
  simpa only [sub_add_cancel] using outside_degree r y t (n-r) (by simpa only [sub_add_cancel])

theorem fibreDegrees_compact {B : Set Y} (c : IsCompact B) :
    (⋃ y ∈ B, fibreDegrees f K y).Finite :=
  (degree_compact t c).subset (iUnion₂_mono fun y _ => fibreDegrees_subset t y)

theorem fibreDegrees_finite (y : Y) : (fibreDegrees f K y).Finite :=
  (degree_finite y t).subset (fibreDegrees_subset t y)

variable (o : IsPullback a b f (i ≫ k)) (u : ∀ n, UniversalDegree f K k n)
variable [PreconnectedSpace Z] [Nonempty D] (w : Z)
include u o

theorem degrees_one_fibre :
    {n | ¬ IsZero (pushGroup a b K n)} = fibreDegrees f K (k.base w) :=
  Set.ext fun n => not_congr (UniversalDegree.one_fibre t.proper t.coherent (u n) o w)

theorem finite_test :
    IsZero ((derivedAfter a b).obj K) ↔
      ∀ n ∈ profileDegrees (Row.profile f K.obj (k.base w)),
        IsZero (fibreGroup f K (k.base w) n) := by
  rw [derived_one_fibre t.proper t.coherent o u w]
  exact ⟨fun h n _ => h n,fun h n => by
    by_contra e
    exact e (h n (fibreDegrees_subset t _ e))⟩
end Oka.Grauert.AnalyticSpace.Cohomology
