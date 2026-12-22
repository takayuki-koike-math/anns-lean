module

public import ANNSUeda.Suspension.ScaledSystem
public import ANNSUeda.UedaAlong

/-! # ANNS IV.7. The fixed comparison really is the unitary normal extension. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve

/-- The Ueda line of the fixed unitary extension. Works without any
hypothesis on the modulus of the multiplier. -/
def comparison : Line S.scaled.domain := S.scaled.ueda S.thin

theorem comparison_equation {a b : ℂ} {x : S.Surface}
    (hx : x ∈ (S.chart a).source ∩ (S.chart b).source) :
    S.wcoord a x = S.comparison.g a b x *
      (S.factor (S.chart a x) (S.chart b x) * S.wcoord b x) := by
  have he := S.scaled.ueda_eq S.thin a b x hx
  change S.weight a x * S.wcoord a x =
    S.comparison.g a b x * (S.scaled.transition a b x * (S.weight b x * S.wcoord b x)) at he
  rw [← mul_assoc (S.scaled.transition a b x),S.scaled_law] at he
  apply mul_left_cancel₀ (S.weight_ne a x)
  rw [he]
  ring

theorem comparison_center (a b : ℂ) (x : S.Surface)
    (hx : x ∈ S.center ∩ ((S.chart a).source ∩ (S.chart b).source)) :
    S.comparison.g a b x = 1 := by
  let γ := fun t : ℂ => S.point ((S.chart b x).1,t)
  let F := S.change (S.chart b x) (S.chart a x)
  let d := S.factor (S.chart a x) (S.chart b x)
  have h0 : ((S.chart b x).1,(0:ℂ)) = S.chart b x := by
    rw [← (S.chart_center hx.2.2).mp hx.1]
  have hr : γ 0 = x := by unfold γ; rw [h0,S.point_chart hx.2.2]
  have hb : ((S.chart b x).1,(0:ℂ)) ∈ S.box b := by
    rw [h0]
    exact (S.chart b).map_source hx.2.2
  have ht : ContDiffAt ℂ ∞ (fun t : ℂ => ((S.chart b x).1,t)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ γ 0 :=
    (S.point_hol hb.1).comp _ ht.contMDiffAt
  have hs : Tendsto γ (𝓝 0) (𝓝 x) := hr ▸ hm.continuousAt.tendsto
  have ho := ((S.chart a).open_source.inter (S.chart b).open_source).mem_nhds hx.2
  have hv : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (S.comparison.g a b) (γ 0) := by
    rw [hr]
    exact (S.comparison.hol a b).contMDiffAt ho
  let g := S.comparison.g a b ∘ γ
  have hg : DifferentiableAt ℂ g 0 :=
    (hv.comp _ hm).contDiffAt.differentiableAt (by simp)
  have he : F =ᶠ[𝓝 0] fun t => g t * (d * t) := by
    filter_upwards [hs ho,hs.eventually (S.transverse hx.2.1 hx.2.2),
      hs.eventually (S.index_locally hx.2.1 hx.2.2),
      ht.continuousAt ((S.open_box _).mem_nhds hb)] with t hy ht' hi hk
    have hw : S.wcoord b (γ t) = t := S.wcoord_point hk
    have hy' : S.wcoord a (γ t) = F (S.wcoord b (γ t)) := ht'
    rw [← hw,← hy',S.comparison_equation hy,hw]
    unfold g d factor
    rw [hi]
    rfl
  have hder : deriv F 0 = g 0 * d := by
    rw [he.deriv_eq]
    change deriv (g * fun t => d * t) 0 = _
    rw [(hg.hasDerivAt.mul ((hasDerivAt_id' (0:ℂ)).const_mul d)).deriv]
    simp
  rw [show deriv F 0 = d from S.change_deriv (S.chart_related hx.2.1 hx.2.2),
    show g 0 = S.comparison.g a b x by simp [g,hr]] at hder
  exact mul_right_cancel₀ (S.factor_nonzero _ _) (hder.symm.trans (one_mul _).symm)

theorem scaled_order : S.scaled.Order 1 :=
  (S.scaled.order_iff_on_center S.thin).mpr S.comparison_center

end Data

end
end ANNS.ChapterIV.Suspension
