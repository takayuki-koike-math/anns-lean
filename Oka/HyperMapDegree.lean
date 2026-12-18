module

public import Oka.HyperMapProfiles
public import Oka.CohomologyRowTest
public import Oka.BundleMapResidueChange

/-! Degreewise comparison of isomorphism tests for maps of cochain complexes. Isomorphisms of residues can be read on the original analytic fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 112000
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
variable (r : ProperTerms f L.obj)

include p l q c

theorem hyper_iso_iff (y : Y) (n : ℤ) :
    IsIso ((fibreFunctor f y n).map φ) ↔
      hyperRank f φ y n = fibreSize f K y n ∧ hyperRank f φ y n = fibreSize f L y n :=
  let _ : FiniteDimensional ℂ ↥((fibreFunctor f y n).obj K) := fibre_finite_each p l y n
  let _ : FiniteDimensional ℂ ↥((fibreFunctor f y n).obj L) := fibre_finite_each q c y n
  Row.Block.isIso_test _

theorem hyper_iso_corank (y : Y) (n : ℤ) :
    IsIso ((fibreFunctor f y n).map φ) ↔
      fibreSize f K y n = fibreSize f L y n ∧ hyperCorank f φ y n = 0 := by
  rw [hyper_iso_iff p l q c]
  have e := hyper_corank_rank q c φ y n
  omega

variable (aK : UniversalDegree f K k n) (aL : UniversalDegree f L k n)
include s aK aL

theorem pushed_iso_iff :
    IsIso ((pushFunctor j g n).map φ) ↔
      ∀ z : Z, IsIso ((fibreFunctor f (k.base z) n).map φ) := by
  refine (iso_iff_residue (aK.here s).free (aL.here s).free).trans (forall_congr' fun z => ?_)
  let _ := (aK.here s).comparison (baseToPoint g z)
  let _ := (aL.here s).comparison (baseToPoint g z)
  exact BundleMap.square_iff (fibreIdentify_natural p l q c s φ (z := z) (n := n))

theorem pushed_corank (z : Z) :
    corank ((pushFunctor j g n).map φ) z = hyperCorank f φ (k.base z) n := by
  let _ := (aK.here s).comparison (baseToPoint g z)
  let _ := (aL.here s).comparison (baseToPoint g z)
  exact (hyper_corank_eq p l q c s φ).symm
end Oka.Grauert.AnalyticSpace.Cohomology
