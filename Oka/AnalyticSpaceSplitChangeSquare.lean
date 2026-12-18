module

public import Oka.AnalyticSpaceSplitCartesian
public import Oka.AnalyticSpaceSplitStein
public import Oka.AnalyticSpaceBasePlain

/-! Pulling the thickened family back, and the commutative square expressing ordinary base change on its two coordinates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension


namespace Split
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M : SheafOfModules.{0} X.R} (m : Coherent X.R M) (h : SteinProjection f)

include sq in
theorem changed_square :
    IsPullback (along m j) (proj (back_coherent m j) ≫ g) (proj m ≫ f) k :=
  (cartesian m j).paste_vert sq

abbrev changed_first :
    space (back_coherent m j) ⟶ space (back_coherent (direct_coherent m f h.proper) k) :=
  map _ _ g (BaseChange.ordinary sq M)

theorem changed_proj :
    changed_first sq m h ≫ proj (back_coherent (direct_coherent m f h.proper) k) =
      proj (back_coherent m j) ≫ g :=
  map_proj _ _ _ _

theorem changed_along :
    changed_first sq m h ≫ along (direct_coherent m f h.proper) k =
      along m j ≫ first m f h.proper := by
  refine Hom.section_ext (fun w => (base_apply sq.w w).symm) ?_
  intro U i s
  let x : Pair Y.T (push f.lift.σ M) U := s
  let a := BaseChange.commutes sq.w
  refine Pair.ext (T := W.T) (a.scalars U x.fst).symm ?_
  exact congrArg (fun t : push f.lift.σ M ⟶
    push k.lift.σ (push g.lift.σ ((BaseChange.pull j).obj M)) => action t U x.snd)
    (BaseChange.ordinary_triangle sq M)
end Split
end Oka.Grauert.AnalyticSpace
