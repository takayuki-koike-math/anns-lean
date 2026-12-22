module

public import Oka.HyperComplexBundles
public import Oka.GenericCohomologyStable

/-! A base change into the good locus makes the new family good everywhere, including on a nonreduced base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 108000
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
variable (s : IsPullback j g f k) (h : ∀ z, k.base z ∉ complexException f K)

include t in
theorem outside_complex (y : Y) :
    y ∉ complexException f K ↔
      (∀ i, y ∉ Generic.exceptional f (K.obj.X i)) ∧
      ∀ p, ∃ r, LocalRank.FreeNear (prefixFamily f K p) y r := by
  rw [complexException,Set.mem_union,not_or,mem_iUnion,not_exists,
    outside_family (prefixFamily_coherent t)]

include t s in
theorem changed_terms : ProperTerms g (changed j K).obj :=
  t.pullback s

include t s h

theorem complex_stable (z : Z) :
    z ∉ complexException g (changed j K) := by
  rw [outside_complex (changed_terms t s)]
  refine ⟨fun i => Generic.stable (t.proper i) (t.coherent i) s
      (fun w => coefficient_good (h w) i) z,?_⟩
  exact fun p => ⟨_,(changed_prefix_bundles t s h p.1.1 p.1.2).near z⟩

theorem complex_stable_change {a : T ⟶ W} (w : IsPullback a b g i) :
    CommutesInAll w (changed j K) :=
  complex_change (changed_terms t s) w (fun u => complex_stable t s h (i.base u))
end Oka.Grauert.AnalyticSpace.Cohomology
