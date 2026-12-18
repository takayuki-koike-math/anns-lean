module

public import Oka.AnalyticSpaceSteinPoint
public import Oka.AnalyticSpaceUnitClosed
public import Oka.AnalyticSpaceSteinUnitTests

/-! A Stein projection on the changed space forces epimorphic degree-zero comparison. At a point of a flat family it even trivializes the pullback of the original direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan


namespace SteinProjection
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

open BaseChange

theorem comparison_epi_of_projection (a : SteinProjection g) :
    Epi (BaseChange.change sq 0 (functions X)) := by
  have e := Evaluated.unit_iso a.structure_iso
  have b : Epi ((BaseChange.pull k).map (Evaluated.unitMap f.lift.σ) ≫ structureArrow sq) := by
    rw [structure_square]
    infer_instance
  have t : Epi (structureArrow sq) := epi_of_epi ((BaseChange.pull k).map (Evaluated.unitMap f.lift.σ)) (structureArrow sq)
  rw [structure_eq,epi_comp_iff_of_isIso] at t
  exact (ordinary_epi _ _).mp t

theorem projection_iff_iso (h : IsProperMap f.base)
    (a : IsIso (BaseChange.change sq 0 (functions X))) :
    SteinProjection g ↔ IsIso ((BaseChange.pull k).map (Evaluated.unitMap f.lift.σ)) := by
  have b : IsIso (structureArrow sq) := by
    have := (ordinary_iso sq (functions X)).mpr a
    rw [structure_eq]
    infer_instance
  rw [← isIso_comp_right_iff _ (structureArrow sq),structure_square,isIso_comp_left_iff]
  exact ⟨fun u => Evaluated.unit_iso u.structure_iso,
    fun _ => iff_unit.mpr ⟨BaseChange.proper sq h,⟨asIso (Evaluated.unitMap g.lift.σ)⟩⟩⟩

theorem fibre_good (f : X ⟶ Y) (h : IsProperMap f.base) (y : Y)
    (a : SteinProjection (pullback.snd f (pointIn y))) :
    TraceChange.Good f.lift 0 y X.scalars (functions X) :=
  (BaseChange.point_epi (FibreProduct.canonical f (pointIn y))
    (properSupport_of_proper h _) 0).mp
      (comparison_epi_of_projection (FibreProduct.canonical f (pointIn y)) a)

theorem fibre_unit (f : X ⟶ Y) (h : IsProperMap f.base) (y : Y)
    (l : FlatAlong f.lift (functions X) y X.scalars)
    (a : SteinProjection (pullback.snd f (pointIn y))) :
    IsIso ((BaseChange.pull (pointIn y)).map (Evaluated.unitMap f.lift.σ)) :=
  (projection_iff_iso (FibreProduct.canonical f (pointIn y)) h
    ((BaseChange.point_iso _ (properSupport_of_proper h _) 0 X.coherent l).mpr
      (fibre_good f h y a))).mp a
end SteinProjection
end Oka.Grauert.AnalyticSpace
