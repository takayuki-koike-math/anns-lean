module

public import Oka.CurveCoordinate

/-! Local division by a coordinate difference and isolated zeros, on arbitrary open curve charts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)


namespace Coordinate

theorem divide (hp : p ∈ U) (a : Coeff B.R U) :
    ∃ (W : Opens Y) (i : W ≤ U), p ∈ W ∧ ∃ d : Coeff B.R W,
      ρ B.R i a - ρ B.R le_top (c.atlas.scalars (B.ev ⟨p,hp⟩ a)) =
        ρ B.R le_top (c.parameter p) * d := by
  obtain ⟨g,hg,he⟩ := c.model.localRep p U hp a
  have hv := he.self_of_nhds hp
  obtain ⟨P,hP,ho,hx⟩ := mem_nhds_iff.mp (he.and
    ((c.model.embedding.continuous.tendsto p).eventually (hg.dslope (c.t p)).eventually_analyticAt))
  let W := U ⊓ (⟨P,ho⟩ : Opens Y)
  obtain ⟨d,hd⟩ := c.model.pull W (dslope g (c.t p)) (fun _ hy => (hP hy.2).2)
  refine ⟨W,inf_le_left,⟨hp,hx⟩,d,B.ext ?_⟩
  intro y
  rw [map_sub,map_mul,B.res,B.res,c.atlas.ev_scalars,c.eval,hd,hv,(hP y.property.2).1]
  exact (sub_smul_dslope g _ _).symm

include c in
theorem zero_or_isolated (hp : p ∈ U) (a : Coeff B.R U) :
    ∃ (W : Opens Y) (i : W ≤ U), p ∈ W ∧
      (ρ B.R i a = 0 ∨ ∀ x : W, x.val ≠ p → B.ev ⟨x.val,i x.property⟩ a ≠ 0) := by
  obtain ⟨g,hg,he⟩ := c.model.localRep p U hp a
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h|h
  · obtain ⟨P,hP,ho,hx⟩ := mem_nhds_iff.mp (he.and
      ((c.model.embedding.continuous.tendsto p).eventually h))
    refine ⟨U ⊓ ⟨P,ho⟩,inf_le_left,⟨hp,hx⟩,Or.inl (B.ext ?_)⟩
    intro x
    rw [B.res,map_zero,(hP x.property.2).1,(hP x.property.2).2]
  · have ht := (c.model.embedding.continuous.tendsto p).eventually
      (eventually_nhdsWithin_iff.mp h)
    obtain ⟨P,hP,ho,hx⟩ := mem_nhds_iff.mp (he.and ht)
    refine ⟨U ⊓ ⟨P,ho⟩,inf_le_left,⟨hp,hx⟩,Or.inr ?_⟩
    intro x hn
    rw [(hP x.property.2).1]
    exact (hP x.property.2).2 fun e => hn (c.model.embedding.injective e)

theorem cancel (p : Y) (a : Coeff B.R U)
    (h : ρ B.R le_top (c.parameter p) * a = 0) : a = 0 := by
  apply B.ext
  intro x
  rw [map_zero]
  have hop (y : U) (hne : y.val ≠ p) : B.ev y a = 0 := by
    have he := congrArg (B.ev y) h
    rw [map_mul,c.eval,map_zero] at he
    exact (mul_eq_zero.mp he).resolve_left
      (sub_ne_zero.mpr (fun e => hne (c.model.embedding.injective e)))
  by_contra hn
  obtain ⟨W,i,hw,he⟩ := near_nonzero x.property hn
  by_cases hxp : x.val = p
  · obtain ⟨y,hy,hy'⟩ := c.other hw
    exact he ⟨y,hy⟩ (hop _ (hxp ▸ hy'))
  exact hn (hop _ hxp)

end Coordinate

end Oka.Grauert.Curve
