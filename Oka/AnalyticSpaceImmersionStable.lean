module

public import Oka.AnalyticSpaceImmersionBase
public import Oka.AnalyticSpaceBaseSquare

/-! Closed immersions are preserved by categorical base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

def isoHomeomorph (e : X ≅ Y) : X ≃ₜ Y where
  toFun := e.hom.base
  invFun := e.inv.base
  left_inv := base_apply e.hom_inv_id
  right_inv := base_apply e.inv_hom_id
  continuous_toFun := e.hom.base.hom.continuous
  continuous_invFun := e.inv.base.hom.continuous

theorem iso_stalk (e : X ≅ Y) (x : X) (s : X.LocalRing x) :
    e.hom.stalkMap x (e.inv.atPoint (e.hom.base x) (base_apply e.hom_inv_id x) s) = s := by
  have a := base_apply e.hom_inv_id x
  exact (at_comp e.hom e.inv x rfl a a s).symm.trans
    ((DFunLike.congr_fun (at_equal e.hom_inv_id x a rfl) s).trans (identity_at x s))

theorem ClosedImmersion.of_iso (e : X ≅ Y) : ClosedImmersion e.hom where
  closed := (isoHomeomorph e).isClosedEmbedding
  onto x s := ⟨_,iso_stalk e x s⟩

theorem ClosedImmersion.stable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
    (h : ClosedImmersion k) (sq : IsPullback j g f k) : ClosedImmersion j := by
  have t := h.isPullback f
  exact (IsPullback.isoIsPullback_hom_fst X Z sq t) ▸
    ((ClosedImmersion.of_iso (IsPullback.isoIsPullback X Z sq t)).comp (h.inverse f).immersion)
end Oka.Grauert.AnalyticSpace
