module

public import Oka.AnalyticSpacePureSplit
public import Oka.AnalyticSpaceBaseFiniteCancel

/-! For any map, the adjunction unit evaluated at the algebra of a finite base change detects mono, epi and isomorphism of the changed structure map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (h : IsProperMap k.base) (e : FiniteOver k.base)

open ProperImage

include sq h e

theorem finite_structure_iso : IsIso (structureArrow sq.flip) := by
  have := finite_ordinary sq.flip (SheafOfModules.unit Z.R) h e Z.coherent
  rw [structure_eq]
  infer_instance

theorem finite_unit_mono :
    Mono (Ringed.unit f.lift.σ (directStructure k)) ↔ Mono (UnitMap.arrow g) := by
  have a := finite_structure_iso sq h e
  have b : IsIso (forward (commutes sq.flip.w) (SheafOfModules.unit W.R)) :=
    (exchange (commutes sq.flip.w) (SheafOfModules.unit W.R)).isIso_hom
  rw [← mono_comp_iff_of_mono _ ((direct f.lift.σ).map (structureArrow sq.flip)),
    structure_triangle,plain,mono_comp_iff_of_mono]
  exact FibreStalk.push_mono k.lift.σ Y.scalars Z.scalars (RingHom.ext k.constants) e _

theorem finite_unit_epi :
    Epi (Ringed.unit f.lift.σ (directStructure k)) ↔ Epi (UnitMap.arrow g) := by
  have a := finite_structure_iso sq h e
  have b : IsIso (forward (commutes sq.flip.w) (SheafOfModules.unit W.R)) :=
    (exchange (commutes sq.flip.w) (SheafOfModules.unit W.R)).isIso_hom
  rw [← epi_comp_iff_of_isIso _ ((direct f.lift.σ).map (structureArrow sq.flip)),
    structure_triangle,plain,epi_comp_iff_of_isIso]
  exact FibreStalk.push_epi k.lift.σ Y.scalars Z.scalars (RingHom.ext k.constants) e _

theorem finite_unit_iso :
    IsIso (Ringed.unit f.lift.σ (directStructure k)) ↔ IsIso (UnitMap.arrow g) := by
  have a := finite_structure_iso sq h e
  have b : IsIso (forward (commutes sq.flip.w) (SheafOfModules.unit W.R)) :=
    (exchange (commutes sq.flip.w) (SheafOfModules.unit W.R)).isIso_hom
  rw [← isIso_comp_right_iff _ ((direct f.lift.σ).map (structureArrow sq.flip)),
    structure_triangle,plain,isIso_comp_right_iff]
  exact FibreStalk.push_iso k.lift.σ Y.scalars Z.scalars (RingHom.ext k.constants) e _
end BaseChange
end Oka.Grauert.AnalyticSpace
