module

public import Oka.HyperFibrePrefix

/-! Generic base change and constructible fibre profiles in every bounded-above range, with no local finiteness of the supports. -/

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

include p l

theorem generic_below (b : ∀ y : Y, IsReduced (Y.LocalRing y)) (m : ℤ) :
    ∃ E : Set Y, AnalyticSubset Y.A E ∧ Dense Eᶜ ∧
      (∀ y ∉ E, ∀ n < m, LocalRank.FreeNear (originalGroup f K n) y (fibreSize f K y n)) ∧
      ∀ {W Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {k : Z ⟶ Y}
        (s : IsPullback j g f k), (∀ z, k.base z ∉ E) →
        ∀ n < m, IsIso (hyperChange s K n) := by
  have t := prefix_terms p l m
  refine ⟨_,complexException_analytic t,complexException_dense t b,?_,?_⟩
  · intro y e n h
    rw [prefix_size f K y m n h]
    exact Generic.free_of_iso (prefixIso f K m n h).symm y (regular_near t e n)
  · intro W Z j g k s e n h
    exact (change_prefix s K n m h).mpr (complex_change t s e n)

theorem stratified_below (m : ℤ) :
    Stratified Y (fun y (n : Set.Iio m) => fibreSize f K y n.val) := by
  have e : (fun y (n : Set.Iio m) => fibreSize f K y n.val) =
      fun y (n : Set.Iio m) => fibreSize f (prefixTo K m) y n.val :=
    funext fun y => funext fun n => prefix_size f K y m n.val n.property
  rw [e]
  have w := (fibre_stratified (prefix_terms p l m)).map (fun a (n : Set.Iio m) => a n.val)
  exact w

theorem stratified_degree (n : ℤ) :
    Stratified Y (fun y => fibreSize f K y n) :=
  (stratified_below p l (n+1)).map (fun a => a ⟨n,show n < n+1 by omega⟩)

theorem level_degree (n : ℤ) (r : ℕ) :
    OnCompacts Y {y | r ≤ fibreSize f K y n} :=
  (stratified_degree p l n).test (r ≤ ·)

theorem vanishing_degree (n : ℤ) :
    OnCompacts Y {y | IsZero (fibreGroup f K y n)} := by
  simp_rw [← fibre_size_zero p l]
  exact (stratified_degree p l n).test (· = 0)
end Oka.Grauert.AnalyticSpace.Cohomology
