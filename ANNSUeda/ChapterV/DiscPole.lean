module

public import ANNSUeda.ChapterV.DivisorWeights

/-! # ANNS V.4.4–5. A punctured upper bound tending to minus infinity forces the central value. -/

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

open MeasureTheory

theorem bound_at_center {d : Set ℂ} {h : ℂ → WithBot ℝ} (hs : SubharmonicOn h d)
    (hz : 0 ∈ d) {b : ℝ} (he : ∀ᶠ y in 𝓝[≠] (0:ℂ), h y ≤ ↑b) :
    h 0 ≤ ↑b := by
  have hn : {y : ℂ | y ≠ 0 → h y ≤ ↑b} ∈ 𝓝 0 := eventually_nhdsWithin_iff.mp he
  obtain ⟨r,hr,hm⟩ := ((small_discs hn).and (hs.mean _ hz)).exists
  have hc : EqOn (clip b h) (fun _ => b) (sphere (0 : ℂ) |r|) := by
    rw [abs_of_pos hr.1]
    intro y hy
    have hn : y ≠ 0 := by
      rintro rfl
      exact hr.1.ne (by simpa using hy)
    have hh := hr.2 (sphere_subset_closedBall hy) hn
    apply WithBot.coe_eq_coe.mp
    rw [Slice.coe_clip,max_eq_left hh]
  have hk := hm b
  rw [circleAverage_congr_sphere hc,circleAverage_const] at hk
  exact hk

theorem pole_at_center {d : Set ℂ} {h : ℂ → WithBot ℝ} (hs : SubharmonicOn h d)
    (hz : 0 ∈ d) (he : ∀ b : ℝ,∀ᶠ y in 𝓝[≠] (0:ℂ),h y ≤ ↑b) :
    h 0 = ⊥ := by
  by_contra hn
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hn
  have hl := bound_at_center hs hz (he (a-1))
  rw [← ha,WithBot.coe_le_coe] at hl
  linarith

end DiscWeights

end
end ANNS.ChapterV
