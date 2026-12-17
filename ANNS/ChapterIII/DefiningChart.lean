module

public import ANNS.ChapterIII.TangentDerivative

/-! # ANNS III.1, p.344. Defining functions from hypersurface charts and smooth extension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 495000

namespace ANNS.ChapterIII.Defining

open Set Filter Function
open scoped Topology ContDiff Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {ρ σ : E → ℝ} {x : E} {k : ℕ∞}

variable {M : Set E} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Φ : OpenPartialHomeomorph E (ℝ × F)}

theorem defines_of_chart (hk : (k:ℕ∞ω) ≠ 0) (hx : x ∈ Φ.source)
    (hc : Φ x = 0) (hΦ : Near k Φ x) (hi : DifferentiableAt ℝ Φ.symm 0)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ M ↔ (Φ y).1 = 0) :
    Defines M k (fun y ↦ (Φ y).1) x := by
  have hd := (show ContDiffAt ℝ k Φ x from Filter.Eventually.self_of_nhds hΦ)
    |>.differentiableAt hk
  have h₀ : Φ.symm 0 = x := hc ▸ Φ.left_inv hx
  have ht : 0 ∈ Φ.target := hc ▸ Φ.map_source hx
  refine ⟨hm.self_of_nhds.mpr (by rw [hc];rfl),?_,hm,?_⟩
  · filter_upwards [hΦ] with _ h using h.fst
  · let P := ContinuousLinearMap.fst ℝ ℝ F
    have h : (P ∘ Φ) ∘ Φ.symm =ᶠ[𝓝 0] P := by
      filter_upwards [Φ.open_target.mem_nhds ht] with y hy
      simp only [Function.comp_apply,Φ.right_inv hy]
    have he := h.fderiv_eq (𝕜 := ℝ)
    have hh : DifferentiableAt ℝ (P ∘ Φ) (Φ.symm 0) := by
      rw [h₀]; exact P.differentiableAt.comp x hd
    rw [fderiv_comp _ hh hi,h₀,P.fderiv] at he
    change fderiv ℝ (P ∘ Φ) x ≠ 0
    intro hz
    rw [hz,ContinuousLinearMap.zero_comp] at he
    have e : (0:ℝ) = 1 := DFunLike.congr_fun he (1,(0:F))
    exact zero_ne_one e

/-- A section given on the flattened level set by a C^k function admits a C^k
ambient extension on a possibly smaller neighborhood. -/
theorem extend_from_chart {g : F → G} {f : E → G}
    (hc : Φ x = 0) (hΦ : Near k Φ x) (hg : Near k g 0)
    (hf : ∀ᶠ y in 𝓝 x, y ∈ M → f y = g (Φ y).2) :
    ∃ V : E → G, Near k V x ∧ ∀ᶠ y in 𝓝 x, y ∈ M → V y = f y := by
  have hp : ContinuousAt Φ x := (show ContDiffAt ℝ k Φ x from
    Filter.Eventually.self_of_nhds hΦ).continuousAt
  have ht : Tendsto (fun y ↦ (Φ y).2) (𝓝 x) (𝓝 0) := by simpa [hc] using hp.snd.tendsto
  refine ⟨fun y ↦ g (Φ y).2,?_,hf.mono fun _ h hy ↦ (h hy).symm⟩
  filter_upwards [ht.eventually hg,hΦ] with y hy h
  exact hy.comp y h.snd

end ANNS.ChapterIII.Defining
