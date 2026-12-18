module

public import Oka.HyperArrowJump
public import Oka.HyperMapDetection

/-! The failure of isomorphism of the derived fibre map is analytic, and success persists near a single fibre along which both complexes are termwise flat. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 110000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a₀ : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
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
open RegularSequence Hyper.Numeric
variable (a₁ : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
variable (a₂ : ∀ i, FlatAlong f.lift (L.obj.X i) y X.scalars)
variable (t' : ProperTerms f L.obj)
variable (b₁ : ∀ y i, FlatAlong f.lift (K.obj.X i) y X.scalars)
variable (b₂ : ∀ y i, FlatAlong f.lift (L.obj.X i) y X.scalars)

include t t'

include a₁ a₂ in
theorem derived_iso_near (h : IsIso ((derivedFibre f y).map φ)) :
    ∀ᶠ z in 𝓝 y, IsIso ((derivedFibre f z).map φ) := by
  have e := (derived_cone_test t.proper t.coherent t'.proper t'.coherent φ y).mp h
  filter_upwards [fibre_near_all (cone_terms t φ t') (cone_flat φ a₁ a₂)] with z u
  apply (derived_cone_test t.proper t.coherent t'.proper t'.coherent φ z).mpr
  exact fun n => Nat.eq_zero_of_le_zero ((u n).trans_eq (e n))

include b₁ b₂

theorem derived_failure :
    AnalyticSubset Y.A {y | ¬ IsIso ((derivedFibre f y).map φ)} := by
  simp_rw [derived_cone_test t.proper t.coherent t'.proper t'.coherent]
  apply profile_jump (cone_terms t φ t') (fun z => cone_flat φ (b₁ z) (b₂ z))
    (fun w => ¬ ∀ n, w n = 0)
  exact fun u v e a b => a fun n => Nat.eq_zero_of_le_zero ((e n).trans_eq (b n))

theorem derived_iso_open :
    IsOpen {y | IsIso ((derivedFibre f y).map φ)} :=
  isClosed_compl_iff.mp (derived_failure t φ t' b₁ b₂).closed
end Oka.Grauert.AnalyticSpace.Cohomology
