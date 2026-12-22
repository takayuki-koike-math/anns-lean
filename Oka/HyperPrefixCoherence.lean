module

public import Oka.HyperPrefixFamily

/-! Grauert coherence for all the prefixes and all other brutal windows, using only termwise proper and coherent supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 118000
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

theorem window_smaller (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (a b : EInt)
    (i : ℤ) : moduleSupport ((Terms.window K a b).obj.X i) ⊆ moduleSupport (K.obj.X i) := by
  change moduleSupport (Terms.term K.obj a b i) ⊆ _
  by_cases h : Terms.active a b i
  · rw [Terms.on_eq K.obj h]
  · rw [Leray.zero_support.mp (Terms.off_zero K.obj h)]
    exact empty_subset _

theorem window_coherent (c : ∀ i, Coherent X.R (K.obj.X i)) (a b : EInt)
    (i : ℤ) : Coherent X.R ((Terms.window K a b).obj.X i) := by
  by_cases h : Terms.active a b i
  · exact (IsComplexSpace.of_space X).stable_coherent.of_iso (Terms.termIso K.obj h) (c i)
  · exact (IsComplexSpace.of_space X).stable_coherent.zero (Terms.off_zero K.obj h)

theorem window_grauert (p : ∀ i, ProperSupport f.base (K.obj.X i))
    (c : ∀ i, Coherent X.R (K.obj.X i)) (a b : EInt) (n : ℤ) :
    Coherent Y.R (originalGroup f (Terms.window K a b) n) :=
  original_coherent f _ (fun i => Godement.proper_subset (p i) (window_smaller K a b i))
    (window_coherent c a b) n

include t in
theorem prefixFamily_coherent (p : PrefixIndex) : Coherent Y.R (prefixFamily f K p) :=
  window_grauert (f := f) (K := K) t.proper t.coherent _ _ _
end Oka.Grauert.AnalyticSpace.Cohomology
