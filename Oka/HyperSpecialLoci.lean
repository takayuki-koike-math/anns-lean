module

public import Oka.HyperSpecialTests

/-! Constructibility of all degrees of failure of specialization and a uniform finite test on compact sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 147000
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

def specialFailures (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (y : Y) :=
  {n | ¬ IsIso (hyperSpecialize f y K n)}

include p l in
theorem special_failure_support (y : Y) (n : ℤ) (h : n ∈ specialFailures f K y) :
    y ∈ moduleSupport (originalGroup f K n) ∨ n ∈ fibreDegrees f K y := by
  by_contra! e
  have a := (special_source_zero p l y n).mpr e.1
  have b := (fibre_size_zero p l y n).mpr (Classical.byContradiction e.2)
  have c := special_balance p l y n
  exact h ((special_iso_defect p l y n).mpr (by omega))

include t

theorem special_failures_stratified :
    Stratified Y (specialFailures f K) := by
  have e : specialFailures f K = fun y => {n | ¬ ((specialProfile f K y n).nullity = 0 ∧
      (specialProfile f K y n).defect = 0)} :=
    funext fun y => Set.ext fun n => not_congr (special_iso_iff t.proper t.coherent y n)
  rw [e]
  exact (special_profiles t).map (fun a => {n | ¬ ((a n).nullity = 0 ∧ (a n).defect = 0)})

theorem special_iso_locus :
    OnCompacts Y {y | ∀ n, IsIso (hyperSpecialize f y K n)} := by
  have h := (special_failures_stratified t).test (· = ∅)
  simpa only [specialFailures,Set.eq_empty_iff_forall_notMem,Set.mem_ofPred_eq,not_not] using h

theorem special_failures_compact {B : Set Y} (c : IsCompact B) :
    (⋃ y ∈ B, specialFailures f K y).Finite := by
  refine (((original_locally_finite t).finite_nonempty_inter_compact c).union
    (fibreDegrees_compact t c)).subset ?_
  intro n e
  obtain ⟨y,b,w⟩ := mem_iUnion₂.mp e
  exact (special_failure_support t.proper t.coherent y n w).imp
    (fun h => ⟨y,h,b⟩) (fun h => mem_iUnion₂.mpr ⟨y,b,h⟩)
end Oka.Grauert.AnalyticSpace.Cohomology
