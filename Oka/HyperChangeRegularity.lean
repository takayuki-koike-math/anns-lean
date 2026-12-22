module

public import Oka.HyperFlatSequencePull
public import Oka.HyperAnalyticChange

/-! Flatness and local upper bounds on the actual derived direct images, tested pointwise. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 164000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
variable (s : IsPullback j g f k)
open Hyper.Exchange Tensor ComplexStalk StalkModule LocalRank
attribute [local instance] StalkModule.structureAt

def FlatImagesAt (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (y : Y) : Prop :=
  ∀ n, FlatAt Y.T Y.scalars (originalGroup f K n) y

def HighImagesAt (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (y : Y) : Prop :=
  ∀ n : ℤ, ∃ m, n ≤ m ∧ Subsingleton (G Y.scalars (originalGroup f K m) y)

def CommutesInAll (s : IsPullback j g f k) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) :
    Prop :=
  ∀ n, IsIso (hyperChange s K n)

theorem flatImagesAt_of_free (h : ∀ n, FiniteLocallyFree (Y := Y) (originalGroup f K n)) (y : Y) :
    FlatImagesAt f K y :=
  fun n => (h n).flat y

theorem highImagesAt_of_support (y : Y) (N : ℤ)
    (h : ∀ m, N ≤ m → y ∉ moduleSupport (originalGroup f K m)) : HighImagesAt f K y :=
  fun n => ⟨max n N, le_max_left _ _, Principal.off_stalk Y.scalars y (h _ (le_max_right _ _))⟩

theorem highImagesAt_of_zero (N : ℤ) (h : ∀ m, N ≤ m → IsZero (originalGroup f K m))
    (y : Y) : HighImagesAt f K y := by
  apply highImagesAt_of_support y N
  intro m e
  rw [Leray.zero_support.mp (h m e)]
  exact notMem_empty _
end Oka.Grauert.AnalyticSpace.Cohomology
