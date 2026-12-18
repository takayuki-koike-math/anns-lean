module

public import Oka.AnalyticSpaceSteinCanonical
public import Oka.AnalyticSpaceSteinTest
public import Oka.AnalyticSpaceBasePoint
public import Oka.AnalyticSpaceBaseStructureFlat

/-! Tests on the original proper map for the canonical Stein comparison. The point criterion works for a flat family over an arbitrary analytic base. -/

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
theorem criterion (k : Z ⟶ Y) :
    IsIso (comparison f k h) ↔ IsIso (BaseChange.comparison f k 0 (functions X)) :=
  SteinChange.criterion (FibreProduct.canonical f k) (factorization f h)
    (FibreProduct.canonical (last f h) k) (factorization (changed f k) (changed_proper f k h))

theorem mixed (k : Z ⟶ Y) (l : ∀ z, FlatAt k z ∨
    (FlatAlong f.lift (functions X) (k.base z) X.scalars ∧
      Good f.lift 0 (k.base z) X.scalars (functions X))) :
    IsIso (comparison f k h) :=
  (criterion f h k).mpr (BaseChange.mixed (FibreProduct.canonical f k)
    (properSupport_of_proper h _) X.coherent 0 l)

theorem point_test (y : Y) (l : FlatAlong f.lift (functions X) y X.scalars) :
    IsIso (comparison f (pointIn y) h) ↔ Good f.lift 0 y X.scalars (functions X) :=
  (criterion f h _).trans (BaseChange.point_iso (FibreProduct.canonical f (pointIn y))
    (properSupport_of_proper h _) 0 X.coherent l)

theorem of_point_tests (k : Z ⟶ Y) (l : ∀ x, FlatAt f x)
    (a : ∀ z, IsIso (comparison f (pointIn (k.base z)) h)) :
    IsIso (comparison f k h) :=
  mixed f h k fun z => Or.inr ⟨structure_along _ l _,
    (point_test f h _ (structure_along _ l _)).mp (a z)⟩

theorem universal_iff (l : ∀ x, FlatAt f x) :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsIso (comparison f k h)) ↔
      ∀ y : Y, IsIso (comparison f (pointIn y) h) :=
  ⟨fun e y => e pt (pointIn y),fun e _ k => of_point_tests f h k l fun _ => e _⟩
end SteinModel
end Oka.Grauert.AnalyticSpace
