module

public import Oka.AnalyticSpaceSteinAdic
public import Oka.AnalyticSpacePureCriterion

/-! The comparison applied to the structural unit in degree zero is the structural unit of the new morphism up to the canonical isomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace SteinProjection
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

open BaseChange

def higherUnit (f : X ⟶ Y) : functions Y ⟶ (image f 0).obj (functions X) :=
  Evaluated.unitMap f.lift.σ ≫ (zeroth f.lift.σ (functions X)).inv

theorem unit_iff (h : IsProperMap f.base) : IsIso (UnitMap.arrow f) ↔ SteinProjection f :=
  ⟨fun _ => iff_unit.mpr ⟨h,⟨asIso (UnitMap.arrow f)⟩⟩,fun a => Evaluated.unit_iso a.structure_iso⟩

theorem higherUnit_iff (h : IsProperMap f.base) : IsIso (higherUnit f) ↔ SteinProjection f :=
  (isIso_comp_right_iff (UnitMap.arrow f) (zeroth f.lift.σ (functions X)).inv).trans (unit_iff h)

theorem higherUnit_change :
    changeOf (higherUnit f) sq ≫ (zeroth g.lift.σ ((BaseChange.pull j).obj (functions X))).hom ≫
        (direct g.lift.σ).map (Ringed.backUnit j.lift.σ).hom =
      (Ringed.backUnit k.lift.σ).hom ≫ UnitMap.arrow g := by
  rw [← structure_square sq,structure_eq,ordinary_eq,changeOf,higherUnit,Functor.map_comp]
  simp only [Category.assoc,functions]

theorem higherUnit_test (h : IsProperMap f.base) :
    IsIso (changeOf (higherUnit f) sq) ↔ SteinProjection g := by
  rw [← unit_iff (BaseChange.proper sq h),
    ← isIso_comp_right_iff _ ((zeroth g.lift.σ ((BaseChange.pull j).obj (functions X))).hom ≫
        (direct g.lift.σ).map (Ringed.backUnit j.lift.σ).hom),higherUnit_change sq,
    isIso_comp_left_iff]

include sq in
theorem pullback_iff :
    SteinProjection g ↔ SteinProjection (pullback.snd f k) := by
  let t := FibreProduct.canonical f k
  constructor
  · intro a
    rw [← IsPullback.isoIsPullback_hom_snd X Z t sq]
    exact (of_iso _).comp a
  intro a
  rw [← IsPullback.isoIsPullback_hom_snd X Z sq t]
  exact (of_iso _).comp a
end SteinProjection
end Oka.Grauert.AnalyticSpace
