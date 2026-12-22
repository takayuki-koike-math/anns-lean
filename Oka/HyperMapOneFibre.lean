module

public import Oka.HyperDegreeMapStrata

/-! A cochain map induces an isomorphism on a given direct image after every nonempty base change exactly when it does on a single fibre of the connected stratum. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 120000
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
variable (s : IsPullback j g f k) {φ : K ⟶ L}
variable (h : AdaptedDegree f φ k n) (o : IsPullback a b f (i ≫ k))

include p l q c h

theorem AdaptedDegree.constant_rank (s : IsPullback j g f k) :
    ConstantRank (Y := Z) ((pushFunctor j g n).map φ) := by
  apply (constant_iff h.reduced (UniversalDegree.here h.source s).free (UniversalDegree.here h.target s).free).mpr
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  filter_upwards with w
  exact (pushed_corank p l q c s φ h.source h.target w).trans
    ((h.constant w z).trans (pushed_corank p l q c s φ h.source h.target z).symm)

variable [PreconnectedSpace Z]

theorem AdaptedDegree.iso_constant (z w : Z) :
    IsIso ((fibreFunctor f (k.base z) n).map φ) ↔
      IsIso ((fibreFunctor f (k.base w) n).map φ) := by
  rw [hyper_iso_corank p l q c,hyper_iso_corank p l q c,h.constant z w,
    UniversalDegree.constant p l h.source z w,UniversalDegree.constant q c h.target z w]

include o in
theorem AdaptedDegree.one_iso [Nonempty D] (z : Z) :
    IsIso ((pushFunctor a b n).map φ) ↔ IsIso ((fibreFunctor f (k.base z) n).map φ) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty D)
  refine (pushed_iso_iff p l q c o φ (UniversalDegree.restrict h.source i) (UniversalDegree.restrict h.target i)).trans ?_
  exact ⟨fun e => (h.iso_constant p l q c (i.base x) z).mp (e x),
    fun e w => (h.iso_constant p l q c (i.base w) z).mpr e⟩
end Oka.Grauert.AnalyticSpace.Cohomology
