module

public import Oka.HyperRankConstructible

/-! Ranks, nullities and cokernel dimensions on genuine fibre hypercohomology with a residue comparison in any degree where both base change maps are invertible. -/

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
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (q : ∀ r, ProperSupport f.base (L.obj.X r)) (c : ∀ r, Coherent X.R (L.obj.X r))
variable (s : IsPullback j g f k) (φ : K ⟶ L)

def hyperCorank (f : X ⟶ Y) (φ : K ⟶ L) (y : Y) (n : ℤ) :=
  Module.finrank ℂ ↥(cokernel ((fibreFunctor f y n).map φ))

def hyperRank (f : X ⟶ Y) (φ : K ⟶ L) (y : Y) (n : ℤ) :=
  Module.finrank ℂ (LinearMap.range ((fibreFunctor f y n).map φ).hom)

def hyperNullity (f : X ⟶ Y) (φ : K ⟶ L) (y : Y) (n : ℤ) :=
  Module.finrank ℂ (LinearMap.ker ((fibreFunctor f y n).map φ).hom)

include q c in
theorem hyper_corank_rank (y : Y) (n : ℤ) :
    hyperCorank f φ y n + hyperRank f φ y n = fibreSize f L y n :=
  let _ : FiniteDimensional ℂ ↥((fibreFunctor f y n).obj L) := fibre_finite_each q c y n
  cokernel_balance ((fibreFunctor f y n).map φ)

include p l in
theorem hyper_rank_nullity (y : Y) (n : ℤ) :
    hyperRank f φ y n + hyperNullity f φ y n = fibreSize f K y n :=
  let _ : FiniteDimensional ℂ ↥((fibreFunctor f y n).obj K) := fibre_finite_each p l y n
  LinearMap.finrank_range_add_finrank_ker _

variable [IsIso (hyperChange (baseToPoint g z) (changed j K) n)]
variable [IsIso (hyperChange (baseToPoint g z) (changed j L) n)]

include p l q c s in
theorem hyper_corank_eq :
    hyperCorank f φ (k.base z) n = corank ((pushFunctor j g n).map φ) z :=
  (fibreCokernelIso ((pushFunctor j g n).map φ) z ((fibreFunctor f (k.base z) n).map φ)
    (fibreIdentify (n := n) (z := z) p l s) (fibreIdentify (n := n) (z := z) q c s)
    (fibreIdentify_natural p l q c s φ)).symm.toLinearEquiv.finrank_eq
end Oka.Grauert.AnalyticSpace.Cohomology
