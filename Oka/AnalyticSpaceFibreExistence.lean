module

public import Oka.AnalyticSpaceFibreDiagonal

/-! The canonical fibre product of two maps, as the inverse image of the diagonal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace FibreProduct
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) (k : Z ⟶ Y)

abbrev ideal := (ProductPatch.diagonal_closed Y).inverse (compare f k)
abbrev space := (ideal f k).space
abbrev inclusion : space f k ⟶ ProductPatch.space X Z := (ideal f k).inclusion

def left : space f k ⟶ X := inclusion f k ≫ ProductPatch.left X Z
def right : space f k ⟶ Z := inclusion f k ≫ ProductPatch.right X Z

theorem square : IsPullback (left f k) (right f k) f k :=
  pullback_of_diagonal f k ((ProductPatch.diagonal_closed Y).isPullback (compare f k))

theorem has : HasPullback f k := (square f k).hasPullback

def pair {W : AnalyticSpace} (a : W ⟶ X) (b : W ⟶ Z) (h : a ≫ f = b ≫ k) :
    W ⟶ space f k := (square f k).lift a b h

variable (a : W ⟶ X) (b : W ⟶ Z) (h : a ≫ f = b ≫ k)

theorem pair_left : pair f k a b h ≫ left f k = a := (square f k).lift_fst _ _ _
theorem pair_right : pair f k a b h ≫ right f k = b := (square f k).lift_snd _ _ _

theorem pair_inclusion : pair f k a b h ≫ inclusion f k = ProductPatch.pair a b := by
  apply ProductPatch.jointly_monic
  · rw [Category.assoc,ProductPatch.pair_left]
    exact pair_left _ _ _ _ _
  rw [Category.assoc,ProductPatch.pair_right]
  exact pair_right _ _ _ _ _
end FibreProduct
end Oka.Grauert.AnalyticSpace
