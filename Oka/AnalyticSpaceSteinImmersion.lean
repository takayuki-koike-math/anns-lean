module

public import Oka.AnalyticSpaceSteinTest
public import Oka.AnalyticSpaceUnitClosed
public import Oka.AnalyticSpaceBaseStructureFlat

/-! For any Stein comparison the monomorphism and closed immersion conditions are equivalent to surjectivity of base change in degree zero. -/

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

theorem immersion_iff :
    ClosedImmersion (comparison sq h t u) ↔ Epi (change sq 0 (functions X)) :=
  (UnitMap.epi_iff_immersion _ (comparison_proper sq h t u)
    (bijective sq h t u).1).symm.trans (comparison_epi sq h t u)

theorem mono_iff :
    Mono (comparison sq h t u) ↔ Epi (change sq 0 (functions X)) :=
  (UnitMap.epi_iff_mono _ (comparison_proper sq h t u)
    (bijective sq h t u).1).symm.trans (comparison_epi sq h t u)

theorem epi_of_mono [a : Mono (change sq 0 (functions X))] :
    Epi (comparison sq h t u) := by
  have b : Mono (UnitMap.arrow (comparison sq h t u)) := (comparison_mono sq h t u).mpr a
  exact UnitMap.epi_of_mono _ (comparison_proper sq h t u) (bijective sq h t u)
end SteinChange
end Oka.Grauert.AnalyticSpace
