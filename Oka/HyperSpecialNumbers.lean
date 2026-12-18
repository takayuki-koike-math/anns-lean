module

public import Oka.HyperDefectChange
public import Oka.HyperCorankSequence

/-! Rank, nullity and source dimension of the actual specialization morphism on hypercohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 126000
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
variable (s : IsPullback j g f k) (w : IsPullback d b g i)

def specialSource (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (y : Y) (n : ℤ) :=
  fibreRank (originalGroup f K n) y

def specialRank (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (y : Y) (n : ℤ) :=
  Module.finrank ℂ (LinearMap.range (hyperSpecialize f y K n).hom)

def specialKernel (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (y : Y) (n : ℤ) :=
  Module.finrank ℂ (LinearMap.ker (hyperSpecialize f y K n).hom)

include p l

theorem special_source_finite (y : Y) (n : ℤ) :
    FiniteDimensional ℂ ↥((residueFunctor y).obj (originalGroup f K n)) :=
  LocalRank.finite Y.T Y.scalars _ y Y.atlas (RingHom.ext (reduce_constant Y))
    (original_coherent f K p l n).1

theorem special_source_zero (y : Y) (n : ℤ) :
    specialSource f K y n = 0 ↔ y ∉ moduleSupport (originalGroup f K n) :=
  LocalRank.size_zero Y.T Y.scalars _ y Y.atlas (RingHom.ext Y.reduce_constant)
    (original_coherent f K p l n).1

theorem special_balance (y : Y) (n : ℤ) :
    specialDefect f K y n + specialRank f K y n = fibreSize f K y n :=
  let _ := fibre_finite_each p l y n
  cokernel_balance (hyperSpecialize f y K n)

theorem special_nullity (y : Y) (n : ℤ) :
    specialRank f K y n + specialKernel f K y n = specialSource f K y n :=
  let _ := special_source_finite p l y n
  LinearMap.finrank_range_add_finrank_ker (hyperSpecialize f y K n).hom

theorem special_size_level (n : ℤ) (r : ℕ) :
    AnalyticSubset Y.A {y | r ≤ specialSource f K y n} :=
  LocalRank.analytic Y.T Y.scalars _ Y.atlas (RingHom.ext Y.reduce_constant)
    (original_coherent f K p l n) r
end Oka.Grauert.AnalyticSpace.Cohomology
