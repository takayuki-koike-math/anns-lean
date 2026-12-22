module

public import ANNSUeda.Suspension.ConjugacyMap

/-! # ANNS IV.7. Local expression of a descended map and of the inverse. -/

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

theorem point_source (hz : z ∈ S.strip) : S.point (z,0) ∈ (S.chart z).source :=
  (S.chart z).map_target (S.box_self (S.middle hz))

theorem point_zero_chart (hz : z ∈ S.strip) : S.chart z (S.point (z,0)) = (z,0) :=
  S.chart_point (S.box_self (S.middle hz))

theorem chart_tendsto (hz : z ∈ S.strip) :
    Tendsto (S.chart z) (𝓝 (S.point (z,0))) (𝓝 (z,0)) := by
  simpa only [S.point_zero_chart hz] using ((S.chart z).continuousAt (S.point_source hz)).tendsto

theorem along_chart (hz : z ∈ S.strip) (a : S.Along T F h z) :
    ∀ᶠ x in 𝓝 (S.point (z,0)),
      F x = T.point ((S.chart z x).1,h (S.chart z x).2) := by
  filter_upwards [(S.chart_tendsto hz).eventually a,
    (S.chart z).open_source.mem_nhds (S.point_source hz)] with x hx h1
  rwa [S.point_chart h1] at hx

theorem along_at (a : S.Along T F h z) (h0 : h 0 = 0) :
    F (S.point (z,0)) = T.point (z,0) := by
  have hh := a.self_of_nhds
  exact hh.trans (by rw [h0])

theorem along_inverse {G : T.Surface → S.Surface} (hz : z ∈ S.strip)
    (a : S.Along T F h z) (b : T.Along S G k z) (hc : ContinuousAt h 0) (h0 : h 0 = 0)
    (e : k ∘ h =ᶠ[𝓝 0] id) :
    G ∘ F =ᶠ[𝓝 (S.point (z,0))] id := by
  have he : ∀ᶠ p : ℂ × ℂ in 𝓝 (z,0), G (F (S.point p)) = S.point p := by
    filter_upwards [a,(point_nhds (z := z) hc h0).eventually b,
      (continuous_snd.continuousAt (x := (z,(0:ℂ)))).eventually e] with p ha hb he
    change k (h p.2) = p.2 at he
    rw [ha,hb,he]
  filter_upwards [(S.chart_tendsto hz).eventually he,
    (S.chart z).open_source.mem_nhds (S.point_source hz)] with x hx hk
  rw [S.point_chart hk] at hx
  exact hx

end Data

end
end ANNS.ChapterIV.Suspension
