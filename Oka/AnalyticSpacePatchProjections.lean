module

public import Oka.AnalyticSpacePatchSpace
public import Oka.AnalyticSpaceOpenFamily

/-! The global projections of the glued product and their effect on the underlying points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace ProductPatch
variable {W X Y Z : AnalyticSpace}
variable {C D E : ProductPatch X Z} {P Q : Opens (X × Z)}
variable {i j : X × Z}

theorem global_left (X Z : AnalyticSpace) :
    ∃! k : space X Z ⟶ X, ∀ i : X × Z, inclusion i ≫ k = (chart i).fst :=
  OpenFamily.glue (C := fun i : X × Z => (chart i).source) (u := inclusion)
    immersion covers (fun i => (chart i).fst)
    (fun _ _ _ _ _ h => (related_of_eq h).left)

theorem global_right (X Z : AnalyticSpace) :
    ∃! k : space X Z ⟶ Z, ∀ i : X × Z, inclusion i ≫ k = (chart i).snd :=
  OpenFamily.glue (C := fun i : X × Z => (chart i).source) (u := inclusion)
    immersion covers (fun i => (chart i).snd)
    (fun _ _ _ _ _ h => (related_of_eq h).right)

def left (X Z : AnalyticSpace) := (global_left X Z).exists.choose
def right (X Z : AnalyticSpace) := (global_right X Z).exists.choose

theorem left_chart (i : X × Z) : inclusion i ≫ left X Z = (chart i).fst :=
  (global_left X Z).exists.choose_spec i

theorem right_chart (i : X × Z) : inclusion i ≫ right X Z = (chart i).snd :=
  (global_right X Z).exists.choose_spec i

theorem base_pair (p : space X Z) :
    ((left X Z).base p,(right X Z).base p) = (p : X × Z) := by
  obtain ⟨i,t,rfl⟩ := covers p
  exact Prod.ext (base_apply (left_chart i) t) (base_apply (right_chart i) t)

theorem left_base (p : space X Z) : (left X Z).base p = p.1 :=
  congrArg Prod.fst (base_pair p)

theorem right_base (p : space X Z) : (right X Z).base p = p.2 :=
  congrArg Prod.snd (base_pair p)
end ProductPatch
end Oka.Grauert.AnalyticSpace
