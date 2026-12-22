module

public import ANNSUeda.ChapterV.CanonicalWeight

/-! # ANNS V.4.4–5. Bounded excess gives a uniform comparison including all points of the support. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


namespace DiscWeights
open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic Real Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X]
  {U V : Set X} {f g : X → WithBot ℝ} {x : X}
local notation "Iₑ" => 𝓘(ℂ,E)

variable {J : Type} {D : Divisor E Z J}
  {φ : J → X → WithBot ℝ}

namespace PshMetric

theorem from_excess (h : PshMetric D φ) (i : J) (x : X)
    (hx : x ∈ D.patch i \ Z) (hle : D.excess φ x ≤ c) :
    φ i x ≤ ↑(logSq (D.eqn i x) + c) := by
  rw [h.formula i x hx] at hle
  have hh := WithBot.coe_le_coe.mpr hle
  rw [coe_positive] at hh
  cases he : φ i x with
  | bot => exact bot_le
  | coe a =>
    rw [he,← WithBot.coe_add] at hh
    have h' := WithBot.coe_le_coe.mp (le_trans le_sup_left hh)
    exact WithBot.coe_le_coe.mpr (by linarith)

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem singular (h : PshMetric D φ) (hb : BoundedAbove Z (D.excess φ)) (i : J)
    (hx : x ∈ D.patch i) (hz : x ∈ Z) : φ i x = ⊥ := by
  obtain ⟨M,hM⟩ := hb
  have h0 : Tendsto (D.eqn i) (𝓝 x) (𝓝 0) := by
    rw [← (D.vanishes i x hx).mpr hz]
    exact (D.hol i).continuousOn.continuousAt ((D.op i).mem_nhds hx)
  have hp := ((D.op i).eventually_mem hx).filter_mono
    (nhdsWithin_le_nhds : 𝓝[Zᶜ] x ≤ 𝓝 x)
  have hn : Tendsto (fun y => ‖D.eqn i y‖) (𝓝[Zᶜ] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (h0.mono_left (nhdsWithin_le_nhds (s := Zᶜ))).norm
    filter_upwards [hp,self_mem_nhdsWithin] with y hy hn using norm_pos_iff.mpr
      (D.nz i y ⟨hy,hn⟩)
  apply On.pole (D := D) i hx (h.psh i)
  intro b
  filter_upwards [hp,self_mem_nhdsWithin,eventually_punctured_iff.mp hM x hz,
    (Real.tendsto_log_nhdsGT_zero.comp hn).eventually (eventually_le_atBot ((b-M)/2))]
    with y hy hn hm hl
  apply (h.from_excess i y ⟨hy,hn⟩ hm).trans
  apply WithBot.coe_le_coe.mpr
  change Real.log ‖D.eqn i y‖ ≤ (b-M)/2 at hl
  unfold logSq
  linarith

/-- One bound works in every frame, including at singular points of the support. -/
theorem domination (h : PshMetric D φ) (hb : BoundedAbove Z (D.excess φ)) :
    ∃ (V : Set X) (c : ℝ),IsOpen V ∧ Z ⊆ V ∧
      ∀ i x,x ∈ D.patch i ∩ V → φ i x ≤ D.canonical i x + ↑c := by
  obtain ⟨c,hc⟩ := hb
  obtain ⟨W,ho,hs,he⟩ := eventually_punctured.mp hc
  refine ⟨W,c,ho,hs,?_⟩
  intro i x hx
  by_cases hz : x ∈ Z
  · rw [h.singular ⟨c,hc⟩ i hx.1 hz]
    exact bot_le
  rw [D.away i x ⟨hx.1,hz⟩,← WithBot.coe_add]
  exact h.from_excess i x ⟨hx.1,hz⟩ (he x ⟨hx.2,hz⟩)

end PshMetric

end DiscWeights

end
end ANNS.ChapterV
