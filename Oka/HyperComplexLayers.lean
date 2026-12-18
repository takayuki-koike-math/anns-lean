module

public import Oka.HyperComplexRestriction

/-! Local freeness and cohomology and base change over each good piece, including its further nonreduced pullbacks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 150000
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

include t

theorem complex_general : General Y (fun _ i z => ComplexOn f K i z) := by
  intro Z i _ r
  have p := changed_terms t (FibreProduct.canonical f i)
  exact ⟨_,complexException_analytic p,complexException_dense p r,fun _ u => u⟩

theorem regular_groups (h : ∀ y, y ∉ complexException f K) (n : ℤ) :
    FiniteLocallyFree (Y := Y) (originalGroup f K n) := by
  have c := original_coherent f K t.proper t.coherent n
  exact ⟨c,fun y => (LocalRank.free_iff Y.T Y.scalars _ _ c).mpr (original_free_near t (h y) n)⟩

theorem regular_prefix_groups (h : ∀ y, y ∉ complexException f K) (m n : ℤ) :
    FiniteLocallyFree (Y := Y) (originalGroup f (prefixTo K m) n) := by
  have c : Coherent Y.R (originalGroup f (prefixTo K m) n) :=
    window_grauert (f := f) (K := K) t.proper t.coherent _ _ n
  exact ⟨c,fun y => (LocalRank.free_iff Y.T Y.scalars _ _ c).mpr (prefix_free_near t (h y) m n)⟩

theorem ComplexOn.on_base (h : ∀ z, ComplexOn f K k z) (s : IsPullback j g f k) :
    (∀ n, FiniteLocallyFree (Y := Z) (originalGroup g (changed j K) n)) ∧
    (∀ m n, FiniteLocallyFree (Y := Z) (originalGroup g (prefixTo (changed j K) m) n)) ∧
    ∀ {D T : AnalyticSpace} {i : D ⟶ Z} {d : T ⟶ W} {b : T ⟶ D} (w : IsPullback d b g i),
      CommutesInAll w (changed j K) ∧ ∀ m, CommutesInAll w (prefixTo (changed j K) m) := by
  have p := changed_terms t s
  have r := ComplexOn.square t h s
  exact ⟨regular_groups p r,regular_prefix_groups p r,fun w =>
    ⟨complex_change p w (fun z => r _),prefix_comparison p w (fun z => r _)⟩⟩
end Oka.Grauert.AnalyticSpace.Cohomology
