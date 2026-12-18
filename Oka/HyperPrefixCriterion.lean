module

public import Oka.HyperPrefixMap
public import Oka.HyperAnalyticPlaced

/-! The actual analytic base change map can be tested on any sufficiently long finite prefix. Neither flatness nor properness is needed for this reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 107000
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

theorem change_along (a : K ⟶ L) (n : ℤ)
    (u : IsIso ((directCoh f.lift.σ n).map a))
    (v : IsIso ((directCoh g.lift.σ n).map ((pull j).mapCochainComplexPlus.map a))) :
    IsIso (hyperChange s K n) ↔ IsIso (hyperChange s L n) := by
  constructor
  · intro h
    exact IsIso.of_isIso_fac_left (hyperChange_natural s a n)
  · intro h
    exact IsIso.of_isIso_fac_right (hyperChange_natural s a n).symm

theorem change_iso (a : K ≅ L) (n : ℤ) :
    IsIso (hyperChange s K n) ↔ IsIso (hyperChange s L n) :=
  change_along s a.hom n (by infer_instance) (by infer_instance)

theorem change_prefix (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (n m : ℤ) (h : n < m) :
    IsIso (hyperChange s K n) ↔ IsIso (hyperChange s (prefixTo K m) n) :=
  (change_iso s (wholeWindow K).symm n).trans
    (change_along s (upperCut K m).g n (prefix_edge _ K m n h)
      (mapped_prefix_edge _ (pull j) K m n h))

theorem CommutesInAll.zero (t : IsZero K) : CommutesInAll s K := by
  intro n
  exact ((pull k).map_isZero ((directCoh f.lift.σ n).map_isZero t)).isIso
    ((directCoh g.lift.σ n).map_isZero ((pull j).mapCochainComplexPlus.map_isZero t)) _
end Oka.Grauert.AnalyticSpace.Cohomology
