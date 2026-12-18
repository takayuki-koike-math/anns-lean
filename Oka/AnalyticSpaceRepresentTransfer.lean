module

public import Oka.AnalyticSpaceRepresentRelation
public import Oka.AnalyticSpaceOpenSectionPull

/-! A section on a chart transfers to every other chart over the same open and gives equal germs on all test spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart OpenPart


namespace Problem
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}
variable {D : Chart F} {P : Opens (Points F)}

theorem transport (C : Chart F) (l : P ≤ D.image)
    (a : Coeff D.source.R (D.area P)) :
    ∃ b : Coeff C.source.R (C.area P),
      ∀ {T : AnalyticSpace} (f : T ⟶ C.source) (g : T ⟶ D.source),
        Related f g → ∀ (t : T) (u : f.base t ∈ C.area P) (v : g.base t ∈ D.area P),
        f.stalkMap t (germ C.source.R u b) = g.stalkMap t (germ D.source.R v a) := by
  obtain ⟨r,h⟩ := transition C l
  have m (x : C.area P) : r.base x ∈ D.area P := by
    change D.base (r.base x) ∈ P
    rw [← h.point]
    exact x.property
  obtain ⟨b,w⟩ := pull_section (C.area P) r m a
  refine ⟨b,?_⟩
  intro T f g e t u v
  let U := pre f.base (C.area P)
  let i := inclusion U
  let j := inclusion (C.area P)
  let p : U := ⟨t,u⟩
  let k := lift (C.area P) (i ≫ f) (fun y => y.property)
  have d : i ≫ f = k ≫ j := (lift_comp _ _ _).symm
  have e' := e.comp i
  rw [d] at e'
  have z : i ≫ g = k ≫ r := e'.unique (h.comp k)
  apply ((immersion U).stalk p).injective
  exact (comp_stalk i f p _).symm.trans ((Hom.agree d p _ u (k.base p).property b).trans
    ((comp_stalk k j p _).trans ((congrArg (k.stalkMap p) (w (k.base p))).trans
      ((comp_stalk k r p _).symm.trans ((Hom.agree z.symm p _ (m (k.base p)) v a).trans
        (comp_stalk i g p _))))))
end Problem
end Oka.Grauert.AnalyticSpace
