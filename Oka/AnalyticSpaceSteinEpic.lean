module

public import Oka.AnalyticSpaceSteinImmersion
public import Oka.AnalyticSpaceUnitDominant

/-! For any Stein comparison, epimorphy is equivalent to injectivity of the base change map in degree zero. This does not require flatness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {P P' : AnalyticSpace} {q : X ⟶ P} {d : P ⟶ Y}
variable {r : P' ⟶ P} {b : P' ⟶ Z}
variable (h : IsSteinFactorization f q d) (t : IsPullback r b d k)
variable {T : AnalyticSpace} {p : W ⟶ T} {l : T ⟶ Z}
variable (u : IsSteinFactorization g p l)

open BaseChange

theorem epi_iff :
    Epi (comparison sq h t u) ↔ Mono (change sq 0 (functions X)) :=
  (UnitMap.mono_iff_epi _ (comparison_proper sq h t u)).symm.trans
    (comparison_mono sq h t u)

theorem bimorphism_iff :
    (Mono (comparison sq h t u) ∧ Epi (comparison sq h t u)) ↔
      IsIso (comparison sq h t u) :=
  (UnitMap.iso_iff_bimorphism _ (comparison_proper sq h t u)).symm

theorem ideal_iff :
    (∀ y, ProperImage.equations (comparison sq h t u) y = ⊥) ↔
      Mono (change sq 0 (functions X)) :=
  (UnitMap.epi_iff_ideal _ (comparison_proper sq h t u)).symm.trans (epi_iff sq h t u)
end SteinChange
end Oka.Grauert.AnalyticSpace
