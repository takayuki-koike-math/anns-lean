module

public import Oka.HyperComplexRegular

/-! Generic base change on a reduced analytic space for all cohomology sheaves of an actual complex, simultaneously and for every analytic pullback. -/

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

include t

theorem prefix_comparison (s : IsPullback j g f k)
    (h : ∀ z, k.base z ∉ complexException f K) (m : ℤ) :
    CommutesInAll s (prefixTo K m) :=
  (prefixes_iff s K (fun i z => Or.inr (regular_last t (h z) i))).mpr
    (fun i => Generic.base_change (t.proper i) (t.coherent i) s
      (fun z => coefficient_good (h z) i)) m

theorem generic_hyperChange (b : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    ∃ E : Set Y, AnalyticSubset Y.A E ∧ Dense Eᶜ ∧
      (∀ y ∉ E, ∀ n, ∃ r, LocalRank.FreeNear (originalGroup f K n) y r) ∧
      ∀ {W Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {k : Z ⟶ Y}
        (s : IsPullback j g f k), (∀ z, k.base z ∉ E) →
        ∀ n, IsIso (hyperChange s K n) :=
  ⟨complexException f K,complexException_analytic t,complexException_dense t b,
    fun _ h => original_free_near t h,fun s h => complex_change t s h⟩

theorem generic_hyperPrefix (b : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    ∃ E : Set Y, AnalyticSubset Y.A E ∧ Dense Eᶜ ∧
      (∀ y ∉ E, ∀ m n, ∃ r, LocalRank.FreeNear (originalGroup f (prefixTo K m) n) y r) ∧
      ∀ {W Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {k : Z ⟶ Y}
        (s : IsPullback j g f k), (∀ z, k.base z ∉ E) →
        ∀ m n, IsIso (hyperChange s (prefixTo K m) n) :=
  ⟨complexException f K,complexException_analytic t,complexException_dense t b,
    fun _ h => prefix_free_near t h,fun s h => prefix_comparison t s h⟩
end Oka.Grauert.AnalyticSpace.Cohomology
