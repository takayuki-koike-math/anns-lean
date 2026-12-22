module

public import Oka.HyperFibreSpecialization
public import Oka.StalkParameter

/-! Transport of a short linear sequence for the stalk map to the actual specialization morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 96000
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

theorem transfer_short {A A' D D' : ModuleCat.{0} ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (u : A ⟶ D) (v : A' ⟶ D') (a : A ≅ A') (b : D ≅ D')
    {l : D' →ₗ[ℂ] V} (h : ShortLinear v.hom l) (e : u = a.hom ≫ v ≫ b.inv) :
    ShortLinear u.hom (l.comp b.hom.hom) := by
  subst u
  exact (h.transport b.toLinearEquiv.symm).ends a.toLinearEquiv (LinearEquiv.refl ℂ V)

variable (f K y) (n : ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
variable (d : G pt.scalars (pushGroup (pullback.fst f (pointIn y))
  (pullback.snd f (pointIn y)) K n) star →ₗ[ℂ] V)

def boundaryAt : fibreGroup f K y n →ₗ[ℂ] V :=
  d.comp (pointGroup (pullback.snd f (pointIn y)) (fibreComplex f K y) n).hom.hom

theorem specialization_short
    (a : ShortLinear (morph pt.scalars star
      (hyperChange (FibreProduct.canonical f (pointIn y)) K n)) d) :
    ShortLinear (hyperSpecialize f y K n).hom (boundaryAt f K y n d) :=
  transfer_short (hyperSpecialize f y K n)
    ((vectorStalk star).map (hyperChange (FibreProduct.canonical f (pointIn y)) K n))
    ((residueToStalk y).app (originalGroup f K n))
    (pointGroup (pullback.snd f (pointIn y)) (fibreComplex f K y) n)
    (l := d) a rfl
end Oka.Grauert.AnalyticSpace.Cohomology
