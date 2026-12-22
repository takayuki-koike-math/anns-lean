module

public import ANNSUeda.ChapterV.DiscEscape

/-! # ANNS V.4.4–5. A transverse punctured disc without smoothness of the divisor. -/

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

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem punctured_disc (i : J) (hx : x ∈ D.patch i) :
    ∃ d : ℂ → X,d 0 = x ∧ MapsTo d (ball 0 2) (D.patch i) ∧
      ContMDiffOn 𝓘(ℂ) Iₑ ∞ d (ball 0 2) ∧ Tendsto d (𝓝[≠] 0) (𝓝[Zᶜ] x) := by
  obtain ⟨d,h0,h1,hm,hd⟩ := leaving (D := D) i hx
  have hz : (0:ℂ) ∈ ball 0 2 := mem_ball_self (by norm_num)
  have hy : (1:ℂ) ∈ ball 0 2 := by simp [mem_ball]
  have ha : AnalyticOnNhd ℂ (D.eqn i ∘ d) (ball 0 2) := by
    intro z hs
    have hh := (((D.hol i).comp hd hm).contMDiffAt (isOpen_ball.mem_nhds hs)).contDiffAt
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact ((hh.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  have he : ∀ᶠ y in 𝓝[≠] (0:ℂ),(D.eqn i ∘ d) y ≠ 0 := by
    apply (ha _ hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro e
    exact D.nz i (d 1) ⟨hm hy,h1⟩ (ha.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball (0:ℂ) 2).isPreconnected hz e hy)
  refine ⟨d,h0,hm,hd,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
  · rw [← h0]
    exact (hd.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).continuousWithinAt
  filter_upwards [he,(isOpen_ball.eventually_mem hz).filter_mono nhdsWithin_le_nhds] with y hn hmem
  exact fun hy => hn ((D.vanishes i _ (hm hmem)).mpr hy)

theorem On.pole (i : J) (hx : x ∈ D.patch i) (h : On E (D.patch i) f)
    (he : ∀ b : ℝ,∀ᶠ y in 𝓝[Zᶜ] x,f y ≤ ↑b) : f x = ⊥ := by
  obtain ⟨d,h0,hm,hd,ht⟩ := punctured_disc (D := D) i hx
  rw [← h0]
  exact pole_at_center (h.disc _ isOpen_ball d hd hm) (mem_ball_self (by norm_num))
    (fun b => ht.eventually (he b))

end DiscWeights

end
end ANNS.ChapterV
