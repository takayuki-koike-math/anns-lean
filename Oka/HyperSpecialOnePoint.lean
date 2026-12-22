module

public import Oka.HyperSpecialBundleTests

/-! One-point tests for the canonical base change map after arbitrary nonempty further base change, even with nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 135000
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
variable (s : IsPullback j g f k)
variable (o : IsPullback a b f (i ≫ k))
variable (h : SpecialDegree f K k n)

theorem special_zero_rank (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (y : Y) (n : ℤ) (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r)) :
    hyperSpecialize f y K n = 0 ↔ specialRank f K y n = 0 := by
  let _ := fibre_finite_each p l y n
  unfold specialRank
  rw [Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
  exact ⟨fun e => by rw [e]; rfl,ModuleCat.hom_ext⟩

include h in
theorem SpecialDegree.all_eq [Nonempty D] (i : D ⟶ Z) (w : Z) (b : SpecialDimensions → Prop) :
    (∀ x : D, b (specialProfile f K (k.base (i.base x)) n)) ↔ b (specialProfile f K (k.base w) n) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty D)
  exact ⟨fun q => (h.constant (i.base x) w) ▸ q x,fun q y => (h.constant w (i.base y)) ▸ q⟩

namespace SpecialDegree
variable [Nonempty D]
include p l o h

theorem one_mono (w : Z) :
    Mono (hyperChange o K n) ↔ Mono (hyperSpecialize f (k.base w) K n) := by
  rw [mono_iff_kernel_ranks (h.further_rank p l o),special_mono_iff p l]
  simp_rw [(h.further_ranks p l o _).1]
  exact h.all_eq i w (fun a => a.nullity = 0)

theorem one_epi (w : Z) :
    Epi (hyperChange o K n) ↔ Epi (hyperSpecialize f (k.base w) K n) := by
  rw [epi_iff_cokernel_ranks (h.further_rank p l o),special_epi_iff p l]
  simp_rw [(h.further_ranks p l o _).2.2]
  exact h.all_eq i w (fun a => a.defect = 0)

theorem one_zero (w : Z) :
    hyperChange o K n = 0 ↔ hyperSpecialize f (k.base w) K n = 0 := by
  rw [zero_iff_image_ranks (h.further_rank p l o),special_zero_rank _ _ _ _ p l]
  simp_rw [(h.further_ranks p l o _).2.1]
  exact h.all_eq i w (fun a => a.rank = 0)

theorem one_iso (w : Z) :
    IsIso (hyperChange o K n) ↔ IsIso (hyperSpecialize f (k.base w) K n) := by
  constructor
  · intro e
    have := (h.one_mono p l o w).mp inferInstance
    have := (h.one_epi p l o w).mp inferInstance
    exact isIso_of_mono_of_epi _
  · intro e
    have := (h.one_mono p l o w).mpr inferInstance
    have := (h.one_epi p l o w).mpr inferInstance
    exact isIso_of_mono_of_epi _
end SpecialDegree
end Oka.Grauert.AnalyticSpace.Cohomology
