module

public import ANNS.ChapterIII.UedaLeadingDeterminant

/-! # ANNS V.4.6. Removing the phase subsequence by compactness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {a b c θ H : ℂ} {t ε : ℝ}
variable {ι : Type} {l : Filter ι} {p : ι → Prop} {w : ι → ℂ}

/-- A conclusion obtained along every convergent refinement of a phase
holds on the original filter. The phase itself need not have a limit. -/
theorem unit_compact (hw : ∀ᶠ i in l, ‖w i‖ = 1)
    (h : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ l' : Filter ι, l' ≤ l →
      Tendsto w l' (𝓝 θ) → ∀ᶠ i in l', p i) :
    ∀ᶠ i in l, p i := by
  by_contra hn
  let f := l ⊓ 𝓟 {i | ¬ p i}
  have hf : f.NeBot := frequently_iff_neBot.mp
    (show ∃ᶠ i in l, ¬ p i from fun he => hn (he.mono fun _ h => not_not.mp h))
  have hs : map w f ≤ 𝓟 (Metric.sphere (0:ℂ) 1) := by
    apply le_principal_iff.mpr
    change ∀ᶠ i in f, w i ∈ Metric.sphere (0:ℂ) 1
    exact (hw.filter_mono inf_le_left).mono fun _ e => by rwa [Metric.mem_sphere,dist_zero_right]
  obtain ⟨θ,hθ,hu⟩ := (isCompact_sphere (0:ℂ) 1).exists_mapClusterPt hs
  obtain ⟨u,he,hc⟩ := mapClusterPt_iff_ultrafilter.mp hu
  rw [Metric.mem_sphere,dist_zero_right] at hθ
  have hn' : ∀ᶠ i in (u : Filter ι), ¬ p i := le_principal_iff.mp (he.trans inf_le_right)
  obtain ⟨i,hi,hp⟩ := (hn'.and (h θ hθ u (he.trans inf_le_left) hc)).exists
  exact hi hp

theorem unit_limit {Y : Type} [TopologicalSpace Y] {y : Y} {g : ι → Y}
    (hw : ∀ᶠ i in l, ‖w i‖ = 1)
    (h : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ l' : Filter ι, l' ≤ l →
      Tendsto w l' (𝓝 θ) → Tendsto g l' (𝓝 y)) :
    Tendsto g l (𝓝 y) := by
  intro U hU
  exact unit_compact hw (p := fun i => g i ∈ U)
    fun θ ht l' he hc => (h θ ht l' he hc).eventually hU

end ANNS.ChapterIII.UedaLevi
