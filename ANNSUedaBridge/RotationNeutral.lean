module

public import ANNSUedaBridge.RotationConvexity

/-! # ANNS V.3.6. A unit multiplier makes the increment of a regular logarithmic pole tend to zero. -/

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

theorem punctured : Tendsto G.e F₀ F₀ := by
  refine tendsto_nhdsWithin_iff.mpr ⟨G.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (G.e.open_source.mem_nhds G.zero),
    self_mem_nhdsWithin] with z hz hn
  exact (G.zero_iff hz).not.mpr hn

theorem back : Tendsto G.e.symm F₀ F₀ := by
  have hc : Tendsto G.e.symm (𝓝 0) (𝓝 0) := by
    simpa only [G.symm_zero] using (G.e.continuousAt_symm G.target).tendsto
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (G.e.open_target.mem_nhds G.target),
    self_mem_nhdsWithin] with z hz hn
  exact fun he => hn (G.e.symm.injOn hz G.target (he.trans G.symm_zero.symm))

theorem neutral (hu : ‖G.multiplier‖ = 1) (h : LogPole H) :
    Tendsto (fun z => H (G.e z) - H z) F₀ (𝓝 0) := by
  obtain ⟨a,ha⟩ := h
  have hr : Tendsto (fun z => G.e z / z) F₀ (𝓝 G.multiplier) := by
    apply (G.regular 0 G.zero).differentiableAt.hasDerivAt.tendsto_slope.congr'
    exact Eventually.of_forall fun z => by rw [slope_def_field,G.fixed,sub_zero,sub_zero]
  have hl := hr.norm.log (norm_ne_zero_iff.mpr G.nonzero)
  rw [hu,Real.log_one] at hl
  have ht := ((ha.comp G.punctured).sub ha).sub (hl.add hl)
  simp only [sub_self,zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,G.punctured.eventually self_mem_nhdsWithin] with z hz he
  change (H (G.e z) + logSq (G.e z)) - (H z + logSq z) -
    (Real.log ‖G.e z / z‖ + Real.log ‖G.e z / z‖) = _
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr he) (norm_ne_zero_iff.mpr hz),logSq,logSq]
  ring

end Germ

end
end ANNS.ChapterIV.Suspension
