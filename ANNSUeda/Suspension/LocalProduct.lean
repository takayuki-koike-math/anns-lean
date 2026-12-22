module

public import ANNSUeda.Suspension.TransverseRestriction

/-! # ANNS IV.7. Over the marked curve the transverse map determines the product germ. -/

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
variable {T : Data} {F : S.Surface → T.Surface} {h k : ℂ → ℂ}

theorem over_along (e : S.τ = T.τ) (b : S.Over T F) (hz : z ∈ S.strip) :
    S.Along T F (S.restrictFiber T F z) z := by
  have hx := (S.point_center (S.middle hz)).mpr rfl
  have hz' : z ∈ T.strip := S.strip_eq T e ▸ hz
  have hd : F (S.point (z,0)) ∈ (T.chart z).source := by
    rw [S.on_zero e b hz]
    exact T.point_source hz'
  obtain ⟨U,hU,hu⟩ := S.any_plaques b hx (S.point_source hz) hd
  have hh := (S.fiber_analytic e b hz).continuousAt
  have hp := (S.point_hol (S.middle hz)).continuousAt
  have hq : Tendsto (fun p : ℂ × ℂ => (z,p.2)) (𝓝 (z,0)) (𝓝 (z,0)) :=
    continuousAt_const.prodMk continuousAt_snd
  filter_upwards [hp hU,hq (hp hU),hp.eventually (b.down _ hx),
    hp ((b.hol _ hx).continuousAt ((T.chart z).open_source.mem_nhds hd)),
    (point_nhds (z := z) hh (S.fiber_fixed e b hz)) ((T.open_box z).mem_nhds
      (T.box_self (T.middle hz'))),
    (S.open_box z).mem_nhds (S.box_self (S.middle hz)),
    hq ((S.open_box z).mem_nhds (S.box_self (S.middle hz)))] with p hu1 hu2 hb hd' hT hS hS'
  apply T.sheet_injective hd' ((T.chart z).map_target hT)
  · rw [T.chart_inv,T.down_point hT.1,← S.base_eq T e]
    exact hb.trans (S.down_point hS.1)
  · rw [T.chart_inv,T.wcoord_point hT]
    exact hu _ hu1 _ hu2 ((S.wcoord_point hS).trans (S.wcoord_point hS').symm)

end Data

end
end ANNS.ChapterIV.Suspension
