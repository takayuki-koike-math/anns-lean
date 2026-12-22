module

public import Oka.HyperPrefixProper

/-! Earlier analytic fibre groups and their dimensions are exactly recovered from a finite prefix. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 99000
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

theorem iso_of_conjugate {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ B} (e : F ≅ G) {a b : A} (u : a ⟶ b) (t : IsIso (G.map u)) :
    IsIso (F.map u) := by
  rw [← isIso_comp_right_iff _ (e.hom.app b),e.hom.naturality]
  infer_instance

theorem fibre_prefix (f : X ⟶ Y)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (y : Y)
    (m n : ℤ) (h : n < m) :
    IsIso ((fibreFunctor f y n).map (prefixProject K m)) := by
  apply iso_of_conjugate (fibrePushIso f y n)
  rw [Functor.comp_map]
  let _ := push_prefix (pullback.fst f (pointIn y)) (pullback.snd f (pointIn y)) K m n h
  infer_instance

def fibrePrefixIso (f : X ⟶ Y)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (y : Y)
    (m n : ℤ) (h : n < m) :
    fibreGroup f K y n ≅ fibreGroup f (prefixTo K m) y n :=
  let _ := fibre_prefix f K y m n h
  asIso ((fibreFunctor f y n).map (prefixProject K m))

theorem prefix_size (f : X ⟶ Y)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (y : Y)
    (m n : ℤ) (h : n < m) :
    fibreSize f K y n = fibreSize f (prefixTo K m) y n :=
  (fibrePrefixIso f K y m n h).toLinearEquiv.finrank_eq
end Oka.Grauert.AnalyticSpace.Cohomology
