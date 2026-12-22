module

public import Oka.HyperPastingTests

/-! The cokernel ranks, and the epi, mono and isomorphism tests are independent of the chosen fibre product. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 113000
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
variable (s : IsPullback j g f k) {c : T ⟶ Z} (u : IsPullback a c f k)

include p l

theorem hyperChange_reselect_iso (n : ℤ) :
    IsIso (hyperChange u K n) ↔ IsIso (hyperChange s K n) := by
  let _ := reselect_iso s u p l n
  rw [← hyperChange_reselect s u,isIso_comp_right_iff]

theorem hyperChange_reselect_epi (n : ℤ) :
    Epi (hyperChange u K n) ↔ Epi (hyperChange s K n) := by
  let _ := reselect_iso s u p l n
  rw [← hyperChange_reselect s u,epi_comp_iff_of_isIso]

theorem hyperChange_reselect_mono (n : ℤ) :
    Mono (hyperChange u K n) ↔ Mono (hyperChange s K n) := by
  let _ := reselect_iso s u p l n
  rw [← hyperChange_reselect s u,mono_comp_iff_of_mono]

theorem hyperChange_reselect_defect (n : ℤ) (z : Z) :
    corank (hyperChange u K n) z = corank (hyperChange s K n) z := by
  let _ := reselect_iso s u p l n
  rw [← hyperChange_reselect s u,corank_comp]
end Oka.Grauert.AnalyticSpace.Cohomology
