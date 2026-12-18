module

public import Oka.AnalyticSpaceOpenRestriction

/-! Postcomposition of pointed local ring maps and cancellation for immersions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticChart
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}

namespace PointData

def post (h : Y ⟶ Z) (a : PointData x Y) : PointData x Z :=
  ⟨h.base a.target,a.hom.comp (h.stalkMap a.target)⟩

theorem post_data (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    post g (f.data x) = (f ≫ g).data x :=
  congrArg (PointData.mk _) (RingHom.ext fun s => (comp_stalk f g x s).symm)

theorem post_inj (h : Y ⟶ Z) (i : Function.Injective h.base)
    (k : ∀ y, Function.Surjective (h.stalkMap y)) :
    Function.Injective (post (x := x) h) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ e
  have t : p = q := i (congrArg target e)
  subst q
  have l : a.comp (h.stalkMap p) = b.comp (h.stalkMap p) :=
    (PointData.mk.inj e).2 |> eq_of_heq
  apply congrArg (PointData.mk p)
  apply RingHom.ext
  intro s
  obtain ⟨u,rfl⟩ := k p s
  exact DFunLike.congr_fun l u

theorem data_at (f : X ⟶ Y) (x : X) (e : f.base x = y) :
    f.data x = PointData.mk y (f.atPoint x e) := by
  subst y
  rfl

theorem of_at {f g : X ⟶ Y} (e : f.base x = y) (t : g.base x = y)
    (k : f.atPoint x e = g.atPoint x t) : f.data x = g.data x := by
  rw [data_at f x e,data_at g x t,k]

end PointData
end Oka.Grauert.AnalyticSpace
