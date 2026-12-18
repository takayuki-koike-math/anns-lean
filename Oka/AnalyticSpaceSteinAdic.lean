module

public import Oka.AnalyticSpaceSteinCriterion
public import Oka.AnalyticSpaceSteinEpic
public import Oka.AnalyticSpacePasteUniversal

/-! Stein factorization commutes with every analytic base change if and only if it commutes with every map from a one-point analytic space, including all infinitesimal structures. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart TraceChange


namespace SteinModel
variable {X Y Z : AnalyticSpace} (f : X ⟶ Y) (h : IsProperMap f.base)

open BaseChange

theorem epic_criterion (k : Z ⟶ Y) :
    Epi (comparison f k h) ↔ Mono (BaseChange.comparison f k 0 (functions X)) :=
  SteinChange.epi_iff (FibreProduct.canonical f k) (factorization f h)
    (FibreProduct.canonical (last f h) k) (factorization (changed f k) (changed_proper f k h))

theorem epic_tests :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), Epi (comparison f k h)) ↔
    ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y), Epi (comparison f i h) := by
  simp only [epic_criterion f h]
  exact universal_mono_tests 0 (properSupport_of_proper h _) X.coherent

theorem monic_criterion (k : Z ⟶ Y) :
    Mono (comparison f k h) ↔ Epi (BaseChange.comparison f k 0 (functions X)) :=
  SteinChange.mono_iff (FibreProduct.canonical f k) (factorization f h)
    (FibreProduct.canonical (last f h) k) (factorization (changed f k) (changed_proper f k h))

theorem monic_tests :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), Mono (comparison f k h)) ↔
    ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y), Mono (comparison f i h) := by
  simp only [monic_criterion f h]
  exact universal_epi_tests 0 (properSupport_of_proper h _) X.coherent

theorem infinitesimal_iff :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsIso (comparison f k h)) ↔
    ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y), IsIso (comparison f i h) := by
  simp only [criterion f h]
  exact universal_iso_tests 0 (properSupport_of_proper h _) X.coherent

theorem of_thick (k : Z ⟶ Y)
    (a : ∀ z : Z, ∀ n, ∃ r ≥ n, IsIso (comparison f ((thickPoint z r).inclusion ≫ k) h)) :
    IsIso (comparison f k h) := by
  simp only [criterion f h] at a ⊢
  exact cofinal_iso (FibreProduct.canonical f k) 0 (properSupport_of_proper h _) X.coherent a
end SteinModel
end Oka.Grauert.AnalyticSpace
