module

public import Oka.AnalyticSpaceBaseStructureArrow

/-! For a Stein projection, the comparison on functions is equivalent to the unit map of the changed morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinProjection
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (h : SteinProjection f)
open BaseChange
include h

theorem change_mono : Mono (change sq 0 (SheafOfModules.unit X.R)) ↔
    Mono (Evaluated.unitMap g.lift.σ) := by
  have a := Evaluated.unit_iso h.structure_iso
  have b : Mono (structureArrow sq) ↔ Mono (ordinary sq (SheafOfModules.unit X.R)) := by
    rw [structure_eq,mono_comp_iff_of_mono]
  have e := congrArg (fun u => Mono u) (structure_square sq)
  rw [mono_comp_iff_of_isIso,mono_comp_iff_of_isIso] at e
  exact (ordinary_mono _ _).symm.trans (b.symm.trans (iff_of_eq e))

theorem change_epi : Epi (change sq 0 (SheafOfModules.unit X.R)) ↔
    Epi (Evaluated.unitMap g.lift.σ) := by
  have a := Evaluated.unit_iso h.structure_iso
  have b : Epi (structureArrow sq) ↔ Epi (ordinary sq (SheafOfModules.unit X.R)) := by
    rw [structure_eq,epi_comp_iff_of_isIso]
  have e := congrArg (fun u => Epi u) (structure_square sq)
  rw [epi_comp_iff_of_epi,epi_comp_iff_of_epi] at e
  exact (ordinary_epi _ _).symm.trans (b.symm.trans (iff_of_eq e))

theorem change_iso : IsIso (change sq 0 (SheafOfModules.unit X.R)) ↔
    IsIso (Evaluated.unitMap g.lift.σ) := by
  have a := Evaluated.unit_iso h.structure_iso
  have b : IsIso (structureArrow sq) ↔ IsIso (ordinary sq (SheafOfModules.unit X.R)) := by
    rw [structure_eq,isIso_comp_right_iff]
  have e := congrArg (fun u => IsIso u) (structure_square sq)
  rw [isIso_comp_left_iff,isIso_comp_left_iff] at e
  exact (ordinary_iso _ _).symm.trans (b.symm.trans (iff_of_eq e))

theorem change_iff : IsIso (change sq 0 (SheafOfModules.unit X.R)) ↔ SteinProjection g :=
  (change_iso sq h).trans
    ⟨fun _ => iff_unit.mpr ⟨BaseChange.proper sq h.proper,⟨asIso (Evaluated.unitMap g.lift.σ)⟩⟩,
      fun a => Evaluated.unit_iso a.structure_iso⟩
end SteinProjection
end Oka.Grauert.AnalyticSpace
