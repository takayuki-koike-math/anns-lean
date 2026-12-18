module

public import Oka.AnalyticSpaceImageComparison
public import Oka.AnalyticSpaceClosedOrder
public import Oka.AnalyticSpaceBaseFlatStable

/-! The proper image factorisation is stable under flat base change, including nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace ProperImage
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (h : IsProperMap f.base)

theorem square_iff :
    IsPullback (inclusion g (BaseChange.proper sq h)) (map sq h) k (inclusion f h) ↔
      ideal g (BaseChange.proper sq h) = (ideal f h).inverse k :=
  ClosedIdeal.pullback_iff (map_over sq h).symm

variable (l : ∀ z, BaseChange.FlatAt k z)
include l

theorem ideal_eq :
    ideal g (BaseChange.proper sq h) = (ideal f h).inverse k :=
  ClosedIdeal.ext fun z => BaseChange.proper_image_at sq h z (l z)

theorem flat_square :
    IsPullback (inclusion g (BaseChange.proper sq h)) (map sq h) k (inclusion f h) :=
  (square_iff sq h).mpr (ideal_eq sq h l)

theorem flat_core :
    IsPullback j (core g (BaseChange.proper sq h)) (core f h) (map sq h) :=
  IsPullback.of_bot (by rw [factorization,factorization]; exact sq)
    (map_core sq h) (flat_square sq h l).flip

theorem flat_map (w : space g (BaseChange.proper sq h)) : BaseChange.FlatAt (map sq h) w :=
  BaseChange.stable (flat_square sq h l) w (l _)
end ProperImage
end Oka.Grauert.AnalyticSpace
