module

public import Oka.HyperMixedComparison

/-! On adjoining a single term, comparison on shorter prefixes reduces comparison on the longer prefix to the ordinary sheaf base change criterion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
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
attribute [local instance] Hyper.direct_left Hyper.direct_comparison Exchange.complex_additive

open Hyper.Terms DerivedCategory
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))

theorem last_coefficient (m : ℤ) :
    CommutesInAll s (lastCut K m).X₁ ↔
      ∀ q, IsIso (BaseChange.change s q (K.obj.X m)) := by
  rw [← placed_criterion s (K.obj.X m) m]
  exact ⟨CommutesInAll.of_iso s (lastIso K m), CommutesInAll.of_iso s (lastIso K m).symm⟩

theorem last_mid (m : ℤ) : (lastCut K m).X₂ = prefixTo K m := rfl

theorem last_end (m : ℤ) : (lastCut K m).X₃ = prefixTo K (m-1) := rfl

theorem prefix_step (m : ℤ) (h : MixedImages f (lastCut K m) k)
    (b : CommutesInAll s (prefixTo K (m-1))) :
    CommutesInAll s (prefixTo K m) ↔ ∀ q, IsIso (BaseChange.change s q (K.obj.X m)) := by
  rw [← last_mid K m,← last_coefficient s K m]
  rw [← last_end K m] at b
  exact ⟨fun u => mixed_left s (last_split K m) h u b,
    fun u => mixed_middle s (last_split K m) h u b⟩

theorem prefix_all (l m : ℤ) [K.obj.IsStrictlyGE l]
    (h : ∀ i, l ≤ i → i ≤ m → MixedImages f (lastCut K i) k)
    (t : ∀ i, l ≤ i → i ≤ m → ∀ q, IsIso (BaseChange.change s q (K.obj.X i))) :
    CommutesInAll s (prefixTo K m) := by
  induction m using Int.inductionOn' (b := l-1) with
  | zero => exact CommutesInAll.zero s (prefix_zero K _ l (by omega))
  | succ i hi ih =>
    have u := ih (fun r a b => h r a (by omega)) (fun r a b => t r a (by omega))
    have v : CommutesInAll s (prefixTo K (i+1-1)) := by simpa using u
    exact (prefix_step s K (i+1) (h _ (by omega) le_rfl) v).mpr (t _ (by omega) le_rfl)
  | pred i hi _ => exact CommutesInAll.zero s (prefix_zero K _ l (by omega))
end Oka.Grauert.AnalyticSpace.Cohomology
