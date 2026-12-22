module

public import ANNSUeda.Suspension.LocalProduct
public import ANNSUeda.Suspension.DeckFrame

/-! # ANNS IV.7. Constancy of the transverse germ on the connected strip. -/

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

theorem along_fiber (a : S.Along T F h z) :
    ∀ᶠ w in 𝓝 (0:ℂ), F (S.point (z,w)) = T.point (z,h w) :=
  (show ContinuousAt (fun w => (z,w)) (0:ℂ) from
    continuousAt_const.prodMk continuousAt_id).eventually a

theorem transverse_nhds (hz : z ∈ S.strip) (hc : ContinuousAt h 0) (h0 : h 0 = 0) :
    ∀ᶠ w in 𝓝 (0:ℂ), (z,h w) ∈ S.box z := by
  have hv : ContinuousAt (fun w => (z,h w)) 0 := continuousAt_const.prodMk hc
  exact hv ((S.open_box z).mem_nhds (by change (z,h 0) ∈ S.box z; rw [h0]; exact S.box_self (S.middle hz)))

theorem restrict_eq (hz : z ∈ T.strip) (a : S.Along T F h z)
    (hc : ContinuousAt h 0) (h0 : h 0 = 0) :
    S.restrictFiber T F z =ᶠ[𝓝 (0:ℂ)] h := by
  filter_upwards [S.along_fiber a,T.transverse_nhds hz hc h0] with w hw ht
  rw [restrictFiber,hw,T.wcoord_point ht]

theorem fiber_constant (e : S.τ = T.τ) (b : S.Over T F) (hz : z ∈ S.strip) :
    S.restrictFiber T F z =ᶠ[𝓝 (0:ℂ)] S.restrictFiber T F 0 := by
  let _ := isPreconnected_iff_preconnectedSpace.mp S.convex_strip.isPreconnected
  let L : S.strip → Filter.Germ (𝓝 (0:ℂ)) ℂ := fun v => S.restrictFiber T F v.val
  have hl : IsLocallyConstant L := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro v
    have hp : ContinuousAt (fun t : S.strip => (t.val,(0:ℂ))) v :=
      continuous_subtypeVal.continuousAt.prodMk continuousAt_const
    have ha := S.over_along e b v.property
    unfold Along at ha
    filter_upwards [hp.eventually ha.eventually_nhds] with u hu
    exact Filter.Germ.coe_eq.mpr (S.restrict_eq (S.strip_eq T e ▸ u.property) hu
      (S.fiber_analytic e b v.property).continuousAt (S.fiber_fixed e b v.property))
  exact Filter.Germ.coe_eq.mp (hl.apply_eq_of_preconnectedSpace ⟨z,hz⟩ ⟨0,S.zero_strip⟩)

theorem fiber_transport (e : S.τ = T.τ) (b : S.Over T F) (hz : z ∈ S.strip) :
    ∀ᶠ w in 𝓝 (0:ℂ), F (S.point (z,w)) = T.point (z,S.restrictFiber T F 0 w) := by
  filter_upwards [S.along_fiber (S.over_along e b hz), S.fiber_constant e b hz]
    with w hw he
  rw [hw,he]

end Data

end
end ANNS.ChapterIV.Suspension
