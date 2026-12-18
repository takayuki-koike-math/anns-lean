module

public import Oka.HyperComplexFree

/-! Stalkwise hypotheses of the comparison theorem for each step in the brutal filtration off the common analytic locus. -/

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
variable (e : y ∉ complexException f K)

include e in
theorem last_flat (m : ℤ) : FlatImagesAt f (lastCut K m).X₁ y := by
  intro n
  rcases le_or_gt m n with v|v
  · obtain ⟨r,w⟩ := ((Generic.outside _ _ _).mp (coefficient_good e m)).2 (n-m).toNat
    have a := Generic.free_of_iso (lastGroupIso f K m n v).symm y w
    let _ : Module.Free (Y.LocalRing y) (G Y.scalars (originalGroup f (lastCut K m).X₁ n) y) :=
      LocalRank.free_of_near Y.scalars _ y a
    exact inferInstanceAs (Module.Flat (Y.LocalRing y)
      (G Y.scalars (originalGroup f (lastCut K m).X₁ n) y))
  · exact (free_zero (Y := Y) (lastGroupZero f K m n v)).flat y

include t e in
theorem regular_last (m : ℤ) :
    RegularImagesAt f (lastCut K m) y := by
  refine ⟨last_flat e m,?_,?_,?_⟩
  · rw [last_mid]
    exact prefix_flat t e m
  · rw [last_end]
    exact prefix_flat t e _
  · rw [last_mid]
    exact prefix_high t m y

include t in
theorem complex_change (s : IsPullback j g f k) (h : ∀ z, k.base z ∉ complexException f K) :
    CommutesInAll s K :=
  complete_comparison s K (fun m z => Or.inr (regular_last t (h z) m))
    (fun i => Generic.base_change (t.proper i) (t.coherent i) s
      (fun z => coefficient_good (h z) i))
end Oka.Grauert.AnalyticSpace.Cohomology
