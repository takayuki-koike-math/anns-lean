module

public import Oka.HyperSpecialNumbers

/-! Simultaneous constructibility of source dimensions and specialization defects, with a form valid below any cutoff even without locally finite supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 122000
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
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (s : IsPullback j g f k) (w : IsPullback d b g i)

include t in
theorem special_source_stratified : Stratified Y (specialSource f K) := by
  refine Stratified.locally_finite (J := fun i y => specialSource f K y i)
    (fun i => nat_stratified (special_size_level t.proper t.coherent i))
    (original_locally_finite t) ?_
  intro i x y a b
  exact ((special_source_zero t.proper t.coherent x i).mpr a).trans
    ((special_source_zero t.proper t.coherent y i).mpr b).symm

include t in
theorem special_defect_stratified : Stratified Y (specialDefect f K) :=
  stratified_minorant t id Function.injective_id (specialDefect_degree t.proper t.coherent)
    (fun y n => Nat.le.intro (special_balance t.proper t.coherent y n))

include p l

theorem special_source_below (m : ℤ) :
    Stratified Y (fun y (n : Set.Iio m) => specialSource f K y n.val) := by
  have h : (fun y (n : Set.Iio m) => specialSource f K y n.val) =
      fun y (n : Set.Iio m) => specialSource f (prefixTo K m) y n.val := by
    funext y n
    exact ((residueFunctor y).mapIso (prefixIso f K m n.val n.property)).toLinearEquiv.finrank_eq
  rw [h]
  exact (special_source_stratified (prefix_terms p l m)).map (fun a (n : Set.Iio m) => a n.val)

theorem special_defect_below (m : ℤ) :
    Stratified Y (fun y (n : Set.Iio m) => specialDefect f K y n.val) := by
  refine stratified_minorant (prefix_terms p l m) Subtype.val Subtype.val_injective
    (fun n => specialDefect_degree p l n.val) ?_
  intro y n
  rw [← prefix_size f K y m n.val n.property]
  exact Nat.le.intro (special_balance p l y n.val)
end Oka.Grauert.AnalyticSpace.Cohomology
