module

public import Oka.HyperPrefixDescent

/-! Flat analytic base change for bounded below complexes with coherent terms proper on their supports. No uniform fibre dimension, upper bound, or local finiteness hypothesis is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 114000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
variable (s : IsPullback j g f k)
open Hyper.Exchange Tensor ComplexStalk StalkModule LocalRank
attribute [local instance] StalkModule.structureAt
attribute [local instance] Hyper.direct_left Hyper.direct_comparison Exchange.complex_additive

open Hyper.Terms DerivedCategory
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
open TraceChange
variable (p : ∀ i, ProperSupport f.base (K.obj.X i))
variable (c : ∀ i, Coherent X.R (K.obj.X i))

include p c

theorem flat_hyperChange (t : ∀ z, BaseChange.FlatAt k z) (n : ℤ) :
    IsIso (hyperChange s K n) :=
  complete_comparison s K (fun _ z => Or.inl (t z))
    (fun i => BaseChange.flat_change s (p i) (c i) t) n

def flatHyperIso (t : ∀ z, BaseChange.FlatAt k z) (n : ℤ) :
    (pull k).obj (originalGroup f K n) ≅ pushGroup j g K n :=
  let _ := flat_hyperChange s K p c t n
  asIso (hyperChange s K n)

theorem flatHyperIso_hom (t : ∀ z, BaseChange.FlatAt k z) (n : ℤ) :
    (flatHyperIso s K p c t n).hom = hyperChange s K n := rfl

theorem mixed_hyperChange (t : ∀ i z, BaseChange.FlatAt k z ∨
    (RegularImagesAt f (lastCut K i) (k.base z) ∧
      RegularSequence.FlatAlong f.lift (K.obj.X i) (k.base z) X.scalars ∧
      ∀ q, Good f.lift q (k.base z) X.scalars (K.obj.X i))) :
    CommutesInAll s K :=
  complete_comparison s K
    (fun i z => (t i z).imp_right fun h => h.1)
    (fun i q => BaseChange.mixed s (p i) (c i) q
      fun z => (t i z).imp_right fun h => ⟨h.2.1,h.2.2 q⟩)
end Oka.Grauert.AnalyticSpace.Cohomology
