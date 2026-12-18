module

public import Oka.CurveRegular

/-! Factorisation by a power of the parameter for a nonzero germ and cancellation in the function ring. -/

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

theorem factor (hp : p ∈ U) (a : Coeff B.R U) :
    ∃ (W : Opens Y) (i : W ≤ U) (hw : p ∈ W),
      ρ B.R i a = 0 ∨ ∃ (n : ℕ) (d : Coeff B.R W), B.ev ⟨p,hw⟩ d ≠ 0 ∧
        ρ B.R i a = ρ B.R le_top (c.parameter p) ^ n * d := by
  obtain ⟨g,hg,he⟩ := c.model.localRep p U hp a
  by_cases hz : ∀ᶠ z in 𝓝 (c.t p), g z = 0
  · obtain ⟨P,hP,ho,hx⟩ := mem_nhds_iff.mp (he.and
      ((c.model.embedding.continuous.tendsto p).eventually hz))
    refine ⟨U ⊓ ⟨P,ho⟩,inf_le_left,⟨hp,hx⟩,Or.inl (B.ext ?_)⟩
    intro x
    rw [B.res,map_zero,(hP x.property.2).1,(hP x.property.2).2]
  obtain ⟨n,b,hb,h0,hf⟩ := hg.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hz
  obtain ⟨P,hP,ho,hx⟩ := mem_nhds_iff.mp (he.and
    ((c.model.embedding.continuous.tendsto p).eventually (hf.and hb.eventually_analyticAt)))
  let W := U ⊓ (⟨P,ho⟩ : Opens Y)
  obtain ⟨d,hd⟩ := c.model.pull W b (fun _ hy => (hP hy.2).2.2)
  refine ⟨W,inf_le_left,⟨hp,hx⟩,Or.inr ⟨n,d,?_,B.ext ?_⟩⟩
  · rw [hd]
    exact h0
  intro x
  rw [B.res,map_mul,map_pow,c.eval,hd,(hP x.property.2).1,(hP x.property.2).2.1,smul_eq_mul]

theorem cancel_eq (p : Y) {a b : Coeff B.R U}
    (h : ρ B.R le_top (c.parameter p) * a = ρ B.R le_top (c.parameter p) * b) :
    a = b :=
  sub_eq_zero.mp (c.cancel p _ (by rw [mul_sub,h,sub_self]))

end Coordinate

end Oka.Grauert.Curve
