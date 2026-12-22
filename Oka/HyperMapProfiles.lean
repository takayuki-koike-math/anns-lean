module

public import Oka.HyperCorankSequence

/-! Constructible ranks and nullities of all fibre maps or of their restrictions to a bounded-above range. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 103000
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
variable (q : ∀ r, ProperSupport f.base (L.obj.X r)) (c : ∀ r, Coherent X.R (L.obj.X r))
variable (s : IsPullback j g f k) (φ : K ⟶ L)
variable (r : ProperTerms f L.obj)

include p l q c in
theorem hyper_rank_below (m : ℤ) :
    Stratified Y (fun y (n : Set.Iio m) => hyperRank f φ y n.val) := by
  have e : (fun y (n : Set.Iio m) => hyperRank f φ y n.val) =
      fun y n => fibreSize f L y n.val - hyperCorank f φ y n.val := by
    funext y n
    rw [← hyper_corank_rank q c φ]
    omega
  rw [e]
  exact (stratified_below q c m).combine (hyper_corank_below p l q c φ m)
    (fun a b n => a n - b n)

include p l q c in
theorem hyper_nullity_below (m : ℤ) :
    Stratified Y (fun y (n : Set.Iio m) => hyperNullity f φ y n.val) := by
  have e : (fun y (n : Set.Iio m) => hyperNullity f φ y n.val) =
      fun y n => fibreSize f K y n.val - hyperRank f φ y n.val := by
    funext y n
    rw [← hyper_rank_nullity p l φ]
    omega
  rw [e]
  exact (stratified_below p l m).combine (hyper_rank_below p l q c φ m)
    (fun a b n => a n - b n)

include r

include p l in
theorem hyper_rank_stratified : Stratified Y (hyperRank f φ) := by
  have e : hyperRank f φ = fun y n => fibreSize f L y n - hyperCorank f φ y n := by
    funext y n
    rw [← hyper_corank_rank r.proper r.coherent φ]
    omega
  rw [e]
  exact (fibre_stratified r).combine (hyper_corank_stratified p l φ r) (fun a b n => a n - b n)

include t

theorem hyper_nullity_stratified : Stratified Y (hyperNullity f φ) := by
  have e : hyperNullity f φ = fun y n => fibreSize f K y n - hyperRank f φ y n := by
    funext y n
    rw [← hyper_rank_nullity t.proper t.coherent φ]
    omega
  rw [e]
  exact (fibre_stratified t).combine (hyper_rank_stratified t.proper t.coherent φ r)
    (fun a b n => a n - b n)

theorem hyper_profiles : Stratified Y (fun y => (fibreSize f K y, fibreSize f L y,
    hyperRank f φ y,hyperNullity f φ y,hyperCorank f φ y)) :=
  (fibre_stratified t).pair ((fibre_stratified r).pair
    ((hyper_rank_stratified t.proper t.coherent φ r).pair
      ((hyper_nullity_stratified t φ r).pair (hyper_corank_stratified t.proper t.coherent φ r))))
end Oka.Grauert.AnalyticSpace.Cohomology
