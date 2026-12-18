module

public import Oka.AnalyticSpaceSteinAllUnits

/-! Stein factorization and arbitrary base change: exact module tests and split square-zero tests on the original base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan


namespace SteinModel
variable {X Y Z : AnalyticSpace} (f : X ⟶ Y) (h : IsProperMap f.base)

open BaseChange

theorem epic_iff_coherent :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), Epi (comparison f k h)) ↔
      ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M →
        Mono (Ringed.unit (first f h).lift.σ ((BaseChange.pull (last f h)).obj M)) := by
  simp only [epic_criterion f h]
  exact SteinChange.universal_mono (factorization f h)

theorem monic_iff_coherent :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), Mono (comparison f k h)) ↔
      ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M →
        Epi (Ringed.unit (first f h).lift.σ ((BaseChange.pull (last f h)).obj M)) := by
  simp only [monic_criterion f h]
  exact SteinChange.universal_epi (factorization f h)

theorem universal_iff_coherent :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsIso (comparison f k h)) ↔
      ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M →
        IsIso (Ringed.unit (first f h).lift.σ ((BaseChange.pull (last f h)).obj M)) := by
  simp only [criterion f h]
  exact SteinChange.universal_iso (factorization f h)

theorem universal_iff_split :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsIso (comparison f k h)) ↔
    ∀ {M : SheafOfModules.{0} Y.R} (m : Coherent Y.R M),
      IsIso (comparison f (Split.proj m) h) := by
  simp only [criterion f h]
  exact SteinChange.universal_split (factorization f h)
end SteinModel
end Oka.Grauert.AnalyticSpace
