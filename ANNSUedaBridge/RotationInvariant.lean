module

public import ANNSUedaBridge.RotationNeutral

/-! # ANNS V.3.6. Convexity of the orbit values forces stability. -/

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


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric
local notation "F₀" => 𝓝[≠] (0:ℂ)
namespace Germ
variable (G : Germ) {H : ℂ → ℝ}

theorem invariant (hu : ‖G.multiplier‖ = 1) (h : LogPole H)
    (hc : LogPole.ConvexStep H G.e) : ∀ᶠ z in F₀, H (G.e z) = H z := by
  have hd := G.neutral hu h
  have ha := h.no_gain G.punctured hc hd
  have ht : ∀ᶠ w in F₀, w ∈ G.e.target :=
    mem_nhdsWithin_of_mem_nhds (G.e.open_target.mem_nhds G.target)
  have he : LogPole.ConvexStep H G.e.symm := by
    filter_upwards [G.back.eventually (G.back.eventually hc),ht,G.back.eventually ht]
      with z hz h₁ h₂
    rw [G.e.right_inv h₂,G.e.right_inv h₁] at hz
    linarith
  have hd' : Tendsto (fun z => H (G.e.symm z) - H z) F₀ (𝓝 0) := by
    have h₀ := (hd.comp G.back).neg
    rw [neg_zero] at h₀
    apply h₀.congr'
    filter_upwards [ht] with z hz
    simp only [comp_apply,G.e.right_inv hz,neg_sub]
  have hb := h.no_gain G.back he hd'
  filter_upwards [ha,G.punctured.eventually hb,
    mem_nhdsWithin_of_mem_nhds (G.e.open_source.mem_nhds G.zero)] with z ha' hb' hz
  rw [G.e.left_inv hz] at hb'
  exact le_antisymm ha' hb'

theorem stable (hu : ‖G.multiplier‖ = 1) (h : LogPole H)
    (hc : LogPole.ConvexStep H G.e) : G.Stable := by
  have hs : ∀ᶠ z in F₀, G.Small z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (G.e.open_source.mem_nhds G.zero),
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hz he
    exact ⟨hz,by simpa only [dist_zero_right] using le_of_lt (mem_ball.mp he)⟩
  obtain ⟨V,_,hV,_,HP,hv⟩ := h.trap G.punctured (hs.and (G.invariant hu h hc))
  change ∀ᶠ z in F₀, z ∈ V at hV
  rw [eventually_nhdsWithin_iff] at hV
  filter_upwards [hV] with w hw
  by_cases hz : w = 0
  · exact by rw [hz]; exact G.trapped_zero
  have ht (n : ℕ) : (G.e : ℂ → ℂ)^[n] w ∈ V := by
    induction n with
    | zero => exact hw hz
    | succ n ih =>
      rw [iterate_succ_apply']
      exact hv _ ih (HP _ ih).2.ge
  exact fun n => (HP _ (ht n)).1

end Germ

end
end ANNS.ChapterIV.Suspension
