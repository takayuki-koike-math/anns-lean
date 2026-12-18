module

public import Oka.HyperSpecialLoci
public import Oka.HyperDegreeStrata
public import Oka.BundleMapChangeImage

/-! Constant rank of the base change morphism over a reduced base on which the source and defect dimensions are constant and further comparisons are stable. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 123000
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
variable (s : IsPullback j g f k)

structure SpecialDegree (f : X ⟶ Y)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (k : Z ⟶ Y) (n : ℤ) : Prop where
  reduced : ∀ z : Z, IsReduced (Z.LocalRing z)
  stable : UniversalDegree f K k n
  constant : ∀ z w : Z, specialProfile f K (k.base z) n = specialProfile f K (k.base w) n

include p l

theorem special_corank (u : UniversalDegree f K k n) (z : Z) :
    corank (hyperChange s K n) z = specialDefect f K (k.base z) n := by
  let _ := (u.here s).comparison (baseToPoint g z)
  exact (specialDefect_from_change p l s z n).symm

variable (h : SpecialDegree f K k n)
include h

theorem SpecialDegree.free :
    FiniteLocallyFree (Y := Z) ((pull k).obj (originalGroup f K n)) := by
  apply (free_iff_constant h.reduced (coherent_pull k (original_coherent f K p l n))).mpr
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  filter_upwards with w
  rw [size_pull,size_pull]
  exact congrArg SpecialDimensions.source (h.constant w z)

theorem SpecialDegree.constant_rank (s : IsPullback j g f k) :
    ConstantRank (Y := Z) (hyperChange s K n) := by
  apply (constant_iff h.reduced (h.free p l) (UniversalDegree.here h.stable s).free).mpr
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  filter_upwards with w
  rw [special_corank p l s h.stable,special_corank p l s h.stable]
  exact congrArg SpecialDimensions.defect (h.constant w z)
end Oka.Grauert.AnalyticSpace.Cohomology
