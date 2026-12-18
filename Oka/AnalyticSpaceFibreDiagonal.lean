module

public import Oka.AnalyticSpaceGraph

/-! Pulling back the diagonal along the product map represents the analytic fibre product. -/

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

abbrev compare := ProductPatch.pair (ProductPatch.left X Z ≫ f) (ProductPatch.right X Z ≫ k)

variable {u : W ⟶ ProductPatch.space X Z} {v : W ⟶ Y}
variable (h : IsPullback u v (compare f k) (ProductPatch.diagonal Y))
include h

theorem comp_left : (u ≫ ProductPatch.left X Z) ≫ f = v := by
  have e := congrArg (· ≫ ProductPatch.left Y Y) h.w
  simpa only [Category.assoc,compare,ProductPatch.diagonal,ProductPatch.graph,
    ProductPatch.pair_left,Category.comp_id] using e

theorem comp_right : (u ≫ ProductPatch.right X Z) ≫ k = v := by
  have e := congrArg (· ≫ ProductPatch.right Y Y) h.w
  simpa only [Category.assoc,compare,ProductPatch.diagonal,ProductPatch.graph,
    ProductPatch.pair_right,Category.comp_id] using e

theorem pullback_of_diagonal :
    IsPullback (u ≫ ProductPatch.left X Z) (u ≫ ProductPatch.right X Z) f k := by
  apply IsPullback.mk' ((comp_left f k h).trans (comp_right f k h).symm)
  · intro T a b p q
    apply h.hom_ext
    · apply ProductPatch.jointly_monic
      · rwa [Category.assoc,Category.assoc]
      rwa [Category.assoc,Category.assoc]
    rw [← comp_left f k h,← Category.assoc a,p,Category.assoc]
  intro T a b e
  have t : ProductPatch.pair a b ≫ compare f k = (a ≫ f) ≫ ProductPatch.diagonal Y := by
    apply ProductPatch.jointly_monic <;>
      simp only [compare,ProductPatch.diagonal,ProductPatch.graph,Category.assoc,
        ProductPatch.pair_left,ProductPatch.pair_right,Category.comp_id,
        ← Category.assoc (ProductPatch.pair a b),e]
  refine ⟨h.lift _ _ t,?_,?_⟩
  · rw [← Category.assoc,h.lift_fst,ProductPatch.pair_left]
  rw [← Category.assoc,h.lift_fst,ProductPatch.pair_right]
end FibreProduct
end Oka.Grauert.AnalyticSpace
