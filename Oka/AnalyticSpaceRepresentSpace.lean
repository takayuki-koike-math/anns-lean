module

public import Oka.AnalyticSpaceRepresentEvaluation

/-! The locally representing spaces glue. Their overlap relation is precisely equality of the corresponding families on all test spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Problem.Cover
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}
variable (c : Cover F) {P Q : Opens (Points F)} {i j : Y}

def space : AnalyticSpace :=
  let _ := c.hausdorff
  let _ := c.compact_neighbourhoods
  let _ := c.countable
  c.covered.space

def inclusion (i : Y) : (c.chart i).source ⟶ c.space :=
  let _ := c.hausdorff
  let _ := c.compact_neighbourhoods
  let _ := c.countable
  c.covered.inclusion (c.compatible i) (c.view_const i)

theorem immersion (i : Y) : OpenImmersion (inclusion c i) :=
  ⟨(c.chart i).embedding,(openChart c i).stalk_bijective⟩

theorem covers_space (p : c.space) : ∃ i, p ∈ range (inclusion c i).base :=
  ⟨_,c.at_point p⟩

variable {c}
variable {T : AnalyticSpace} {f : T ⟶ (c.chart i).source} {g : T ⟶ (c.chart j).source}

theorem eq_of_related (h : Related f g) :
    f ≫ inclusion c i = g ≫ inclusion c j := by
  refine Hom.ext (fun t => h.point t) ?_
  intro t P u v s
  exact (comp_stalk f (inclusion c i) t _).trans
    ((congrArg (f.stalkMap t) (pullAt_germ (inclusion c i).lift _ u s)).trans
      ((pieces_match s i j f g h t u v).trans
        ((congrArg (g.stalkMap t) (pullAt_germ (inclusion c j).lift _ v s)).symm.trans
          (comp_stalk g (inclusion c j) t _).symm)))

theorem related_of_eq (h : f ≫ inclusion c i = g ≫ inclusion c j) : Related f g := by
  obtain ⟨k,e⟩ := Related.exists_lift (c.chart j) f (by
    intro t
    change (f ≫ inclusion c i).base t ∈ (c.chart j).image
    rw [h]
    exact (c.chart j).mem (g.base t))
  have := (immersion c j).mono
  have b : k = g := (cancel_mono (inclusion c j)).mp ((eq_of_related e).symm.trans h)
  exact b ▸ e
end Problem.Cover
end Oka.Grauert.AnalyticSpace
