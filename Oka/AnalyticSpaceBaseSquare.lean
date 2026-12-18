module

public import Oka.AnalyticSpaceBasePoints
public import Oka.SquareArtinCartesian

/-! The underlying ringed and topological squares of a categorical pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

theorem commutes (e : j ≫ f = g ≫ k) : BaseSquare.Commutes f.lift.σ g.lift.σ j.lift.σ k.lift.σ where
  square := base_apply e
  scalars U s := by
    apply GermFamily.germ_ext
    intro w
    have q : (g ≫ k).base w.val ∈ U := w.property
    have p : (j ≫ f).base w.val ∈ U := BaseSquare.includeOpen (base_apply e) U w.property
    refine (StalkRing.restrict W.R (BaseSquare.includeOpen (base_apply e) U) w.property _).trans ?_
    exact (pullAt_germ (j ≫ f).lift w.val p s).symm.trans
      ((Hom.agree e w.val U p q s).trans (pullAt_germ (g ≫ k).lift w.val q s))

theorem cartesian : BaseSquare.Cartesian (commutes sq.w) := ⟨embedding sq,pair sq⟩

theorem bijective (p : Z) : Function.Bijective (BaseSquare.onFibre (commutes sq.w) p) :=
  BaseSquare.cartesian_bijective _ _ (cartesian sq)

include sq in
theorem proper (h : IsProperMap f.base) : IsProperMap g.base :=
  BaseSquare.cartesian_proper _ (cartesian sq) h
end BaseChange
end Oka.Grauert.AnalyticSpace
