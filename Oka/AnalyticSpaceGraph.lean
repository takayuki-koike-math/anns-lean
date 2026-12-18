module

public import Oka.AnalyticSpacePatchProduct

/-! Sections, graphs and the diagonal of separated analytic spaces are closed immersions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

theorem ClosedImmersion.of_retraction {j : X ⟶ Y} {r : Y ⟶ X}
    (h : j ≫ r = 𝟙 X) : ClosedImmersion j where
  closed := Function.LeftInverse.isClosedEmbedding
    (show Function.LeftInverse r.base j.base from base_apply h)
    r.base.hom.continuous j.base.hom.continuous
  onto x := by
    intro s
    have l : (j ≫ r).base x = x := base_apply h x
    exact ⟨r.atPoint (j.base x) l s,
      (at_comp j r x rfl l l s).symm.trans
        ((DFunLike.congr_fun (at_equal h x l rfl) s).trans (identity_at x s))⟩

namespace ProductPatch

def graph (f : X ⟶ Y) := pair (𝟙 X) f
def diagonal (X : AnalyticSpace) := graph (𝟙 X)

theorem graph_left (f : X ⟶ Y) : graph f ≫ left X Y = 𝟙 X := pair_left _ _
theorem graph_right (f : X ⟶ Y) : graph f ≫ right X Y = f := pair_right _ _
theorem graph_closed (f : X ⟶ Y) : ClosedImmersion (graph f) :=
  ClosedImmersion.of_retraction (graph_left f)
theorem diagonal_closed (X : AnalyticSpace) : ClosedImmersion (diagonal X) :=
  graph_closed (𝟙 X)

theorem graph_base (f : X ⟶ Y) (x : X) : (graph f).base x = (x,f.base x) :=
  pair_base _ _ x

end ProductPatch
end Oka.Grauert.AnalyticSpace
