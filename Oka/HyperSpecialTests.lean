module

public import Oka.HyperSpecialProfiles

/-! Numerical isomorphism, epimorphism and monomorphism criteria for the actual comparison with the cohomology of a fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 115000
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

include p l

theorem special_mono_iff (y : Y) (n : ℤ) :
    Mono (hyperSpecialize f y K n) ↔ specialKernel f K y n = 0 := by
  let _ := special_source_finite p l y n
  exact (ModuleCat.mono_iff_injective _).trans (injective_test (hyperSpecialize f y K n).hom)

theorem special_epi_iff (y : Y) (n : ℤ) :
    Epi (hyperSpecialize f y K n) ↔ specialDefect f K y n = 0 := by
  let _ := fibre_finite_each p l y n
  exact (ModuleCat.epi_iff_surjective _).trans
    (surjective_test (hyperSpecialize f y K n).hom (special_balance p l y n))

theorem special_iso_iff (y : Y) (n : ℤ) :
    IsIso (hyperSpecialize f y K n) ↔
      specialKernel f K y n = 0 ∧ specialDefect f K y n = 0 := by
  rw [← special_mono_iff p l,← special_epi_iff p l]
  exact ⟨fun _ => ⟨inferInstance,inferInstance⟩,fun h => by
    let _ := h.1
    let _ := h.2
    exact isIso_of_mono_of_epi _⟩

theorem special_iso_defect (y : Y) (n : ℤ) :
    IsIso (hyperSpecialize f y K n) ↔
      specialSource f K y n = fibreSize f K y n ∧ specialDefect f K y n = 0 := by
  rw [special_iso_iff p l]
  have e := special_nullity p l y n
  have v := special_balance p l y n
  omega

theorem special_tests (n : ℤ) :
    OnCompacts Y {y | Mono (hyperSpecialize f y K n)} ∧
    OnCompacts Y {y | Epi (hyperSpecialize f y K n)} ∧
    OnCompacts Y {y | IsIso (hyperSpecialize f y K n)} := by
  simp_rw [special_iso_iff p l,special_mono_iff p l,special_epi_iff p l]
  have t := special_degree p l n
  exact ⟨t.test (fun a => a.nullity = 0),t.test (fun a => a.defect = 0),
    t.test (fun a => a.nullity = 0 ∧ a.defect = 0)⟩
end Oka.Grauert.AnalyticSpace.Cohomology
