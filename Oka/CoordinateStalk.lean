module

public import Oka.CoordinateSection

/-! The stalk in an open chart is the ring of analytic germs at the origin, with the same evaluation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Coordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing RingTheory.Sequence
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {I : Type} [Fintype I] {p : Y} {U V : Opens Y}
variable (c : Patch B I)

variable (p : Y)

theorem realize (a : GermRing I) :
    ∃ (U : Opens Y) (h : p ∈ U) (s : Coeff B.R U), atPoint c h s = a := by
  obtain ⟨f,hf,rfl⟩ := Coordinate.repr a
  let g := fun z : Space I => f (z - c.t p)
  have hg : AnalyticAt ℂ g (c.t p) :=
    hf.comp_of_eq (f := fun z => z - c.t p)
      (analyticAt_id.sub analyticAt_const) (sub_self _)
  have h := (embedding c).continuous.continuousAt.eventually hg.eventually_analyticAt
  obtain ⟨W,e,ho,hw⟩ := mem_nhds_iff.mp h
  let U : Opens Y := ⟨W,ho⟩
  obtain ⟨s,hs⟩ := c.model.pull U g (fun _ hy => e hy)
  refine ⟨U,hw,s,((represents c hw s hg).mpr
    (Eventually.of_forall fun y hy => hs ⟨y,hy⟩)).trans ?_⟩
  apply Subtype.ext
  exact Germ.coe_eq.mpr (Eventually.of_forall fun z =>
    congrArg f (add_sub_cancel_right z (c.t p)))

theorem stalk_model :
    ∃ e : stalk B.R p ≃+* GermRing I,
      ∀ (U : Opens Y) (h : p ∈ U) (s : Coeff B.R U), e (germ B.R h s) = atPoint c h s := by
  apply StalkModel.equiv (StalkRing.presheaf B.R) p (fun _ h s => atPoint c h s)
  · intro U V i h s
    exact Coordinate.restrict c i.le h s
  · intro U h s t he
    obtain ⟨V,hv,i,hi⟩ := Coordinate.local_eq c h s t he
    exact ⟨V,hv,homOfLE i,hi⟩
  · exact realize c p
  · exact fun _ h s t => Coordinate.add c h s t
  · exact fun _ h s t => Coordinate.mul c h s t

def stalkEquiv : stalk B.R p ≃+* GermRing I := (stalk_model c p).choose

theorem stalk_germ (h : p ∈ U) (s : Coeff B.R U) :
    stalkEquiv c p (germ B.R h s) = atPoint c h s :=
  (stalk_model c p).choose_spec U h s

theorem eval_stalk (x : stalk B.R p) :
    HolGerm.value (stalkEquiv c p x) = StalkRing.eval (unthick B) p x := by
  obtain ⟨U,_,h,s,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [stalk_germ,atPoint,germAt_value,eval_germ]
  exact ((agrees c h s).self_of_nhds h).symm
end Oka.Grauert.Coordinate
