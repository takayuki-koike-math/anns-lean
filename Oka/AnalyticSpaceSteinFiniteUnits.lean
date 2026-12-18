module

public import Oka.AnalyticSpaceSteinSplitUnits

/-! For a finite base change, the structural comparison is tested by the adjunction unit on the pullback of the finite algebra to the Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinChange
variable {X Y P Z : AnalyticSpace} {f : X ⟶ Y} {q : X ⟶ P} {d : P ⟶ Y}
variable (h : IsSteinFactorization f q d)

open BaseChange
variable {k : Z ⟶ Y} (p : IsProperMap k.base) (e : FiniteOver k.base)

theorem unit_tests {M N : SheafOfModules.{0} P.R} (u : M ⟶ N) [IsIso u] (q : X ⟶ P) :
    (Mono (Ringed.unit q.lift.σ M) ↔ Mono (Ringed.unit q.lift.σ N)) ∧
    (Epi (Ringed.unit q.lift.σ M) ↔ Epi (Ringed.unit q.lift.σ N)) ∧
    (IsIso (Ringed.unit q.lift.σ M) ↔ IsIso (Ringed.unit q.lift.σ N)) := by
  let w := (direct q.lift.σ).map ((BaseChange.pull q).map u)
  have a := Ringed.unit_natural q.lift.σ u
  refine ⟨?_,?_,?_⟩
  · rw [← mono_comp_iff_of_mono _ w,a,mono_comp_iff_of_isIso]
  · rw [← epi_comp_iff_of_isIso _ w,a,epi_comp_iff_of_epi]
  rw [← isIso_comp_right_iff _ w,a,isIso_comp_left_iff]

include h p e

theorem finite_mono :
    Mono (BaseChange.comparison f k 0 (functions X)) ↔
      Mono (Ringed.unit q.lift.σ ((BaseChange.pull d).obj (ProperImage.directStructure k))) := by
  let sq := FibreProduct.canonical f k
  let t := FibreProduct.canonical d k
  have a := finite_structure_iso t p e
  exact (first_mono sq h t).trans
    ((finite_unit_mono (square sq h t) (BaseChange.proper t.flip p)
      (finite_over t.flip p e)).symm.trans
        (unit_tests (structureArrow t.flip) q).1.symm)

theorem finite_epi :
    Epi (BaseChange.comparison f k 0 (functions X)) ↔
      Epi (Ringed.unit q.lift.σ ((BaseChange.pull d).obj (ProperImage.directStructure k))) := by
  let sq := FibreProduct.canonical f k
  let t := FibreProduct.canonical d k
  have a := finite_structure_iso t p e
  exact (first_epi sq h t).trans
    ((finite_unit_epi (square sq h t) (BaseChange.proper t.flip p)
      (finite_over t.flip p e)).symm.trans
        (unit_tests (structureArrow t.flip) q).2.1.symm)

theorem finite_iso :
    IsIso (BaseChange.comparison f k 0 (functions X)) ↔
      IsIso (Ringed.unit q.lift.σ ((BaseChange.pull d).obj (ProperImage.directStructure k))) := by
  let sq := FibreProduct.canonical f k
  let t := FibreProduct.canonical d k
  have a := finite_structure_iso t p e
  exact (first_iso sq h t).trans
    ((finite_unit_iso (square sq h t) (BaseChange.proper t.flip p)
      (finite_over t.flip p e)).symm.trans
        (unit_tests (structureArrow t.flip) q).2.2.symm)
end SteinChange
end Oka.Grauert.AnalyticSpace
