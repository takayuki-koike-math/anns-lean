module

public import Oka.HyperFibreConstructible
public import Oka.BundleMapDetection

/-! Finiteness of individual hypercohomology groups on every fibre with no local finiteness or common support condition. -/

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

include p l

theorem fibre_finite_each (y : Y) (n : ℤ) :
    FiniteDimensional ℂ ↥(fibreGroup f K y n) := by
  let s := FibreProduct.canonical f (pointIn y)
  let g := pullback.snd f (pointIn y)
  have m := original_coherent g (fibreComplex f K y)
    (fun r => proper_module s (p r)) (fun r => coherent_pull _ (l r)) n
  let _ : FiniteDimensional ℂ ↥((vectorStalk star).obj
      (originalGroup g (fibreComplex f K y) n)) :=
    BaseChange.point_finite _ m.1 star
  let e := (pointGroup g (fibreComplex f K y) n).symm.toLinearEquiv
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem fibre_size_zero (y : Y) (n : ℤ) :
    fibreSize f K y n = 0 ↔ IsZero (fibreGroup f K y n) := by
  let _ := fibre_finite_each p l y n
  rw [fibreSize,ModuleCat.isZero_iff_subsingleton,Module.finrank_zero_iff]
end Oka.Grauert.AnalyticSpace.Cohomology
