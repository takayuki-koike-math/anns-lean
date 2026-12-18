module

public import Oka.AnalyticSpaceClosed

/-! The exact factorization criterion for a closed analytic subspace, with no prior assumption on the image of points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace ClosedIdeal
variable {W X Y Z : AnalyticSpace}
variable (F : ClosedIdeal Y)

variable (f : X ⟶ Y) (h : F.Killed f)

def descend : X ⟶ F.space :=
  let t := F.lands f h
  let m := ClosedQuotient.descend Y.T F.ideal f.lift Y.atlas F.finite t h
  ⟨ClosedQuotient.into f.base t,ClosedQuotient.intoMap t f.hol,m,by
    intro x z
    have u := F.inclusion.linear (ClosedQuotient.into f.base t x) z
    exact (congrArg (pullAt m x) u.symm).trans
      ((ClosedQuotient.descend_germ Y.T F.ideal f.lift Y.atlas F.finite t h x _).trans
        (f.linear x z))⟩

theorem descend_base (x : X) :
    F.inclusion.base ((F.descend f h).base x) = f.base x := rfl

theorem descend_stalk (x : X) (s : Y.LocalRing (f.base x)) :
    (F.descend f h).stalkMap x (F.inclusion.stalkMap ((F.descend f h).base x) s) =
      f.stalkMap x s :=
  ClosedQuotient.descend_germ Y.T F.ideal f.lift Y.atlas F.finite (F.lands f h) h x s

theorem descend_comp : F.descend f h ≫ F.inclusion = f := by
  apply Hom.ext (f := F.descend f h ≫ F.inclusion) (g := f) (F.descend_base f h)
  intro x U _ hy s
  exact (comp_stalk (F.descend f h) F.inclusion x _).trans
    (F.descend_stalk f h x (germ Y.R hy s))

theorem factor_iff : (∃! g : X ⟶ F.space, g ≫ F.inclusion = f) ↔ F.Killed f := by
  constructor
  · rintro ⟨g,rfl,_⟩
    exact F.killed.comp F g
  intro t
  exact ⟨F.descend f t,F.descend_comp f t,fun g e =>
    (cancel_mono F.inclusion).mp (e.trans (F.descend_comp f t).symm)⟩

theorem inverse_iff (g : Z ⟶ X) :
    (F.inverse f).Killed g ↔ F.Killed (g ≫ f) := by
  constructor
  · intro t z s hs
    exact (comp_stalk g f z s).trans (t z (Ideal.mem_map_of_mem (f.stalkMap _) hs))
  intro t z
  apply Ideal.map_le_iff_le_comap.mpr
  intro s hs
  exact (comp_stalk g f z s).symm.trans (show (g ≫ f).stalkMap z s = 0 from t z hs)
end ClosedIdeal
end Oka.Grauert.AnalyticSpace
