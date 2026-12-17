module

public import ANNS.ChapterIII.DefiningFunction
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # ANNS III.1.12(iv). A specified side determines the sign of the factor -/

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

variable {a : E → ℝ} {M : Set E}

theorem positive_factor (hz : ρ x = 0) (h : fderiv ℝ ρ x ≠ 0)
    (hc : ContinuousAt a x) (hu : a x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, σ y = a y * ρ y)
    (hside : ∀ᶠ y in 𝓝 x, ρ y < 0 ↔ σ y < 0) : 0 < a x := by
  by_contra! hneg
  have hm : IsLocalMin ρ x := by
    filter_upwards [hc.eventually (gt_mem_nhds (lt_of_le_of_ne hneg hu)),he,hside] with y hy hy' hy''
    show ρ x ≤ ρ y
    rw [hz]
    by_contra! hd
    exact (hy''.mp hd).not_ge (hy'.symm ▸ (mul_pos_of_neg_of_neg hy hd).le)
  exact h hm.fderiv_eq_zero

/-- The same neighborhood works for the factor, both equations, all their
zero-level points, and the chosen orientation, when a side has been specified. -/
theorem comparison [CompleteSpace E] (hr : Defines M (k+1) ρ x) (hs : Defines M (k+1) σ x)
    (hk : (k : ℕ∞ω) ≠ 0) (hU : U ∈ 𝓝 x) :
    ∃ (V : Set E) (a : E → ℝ), x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ k a V ∧
      (∀ y ∈ V, a y ≠ 0 ∧ σ y = a y * ρ y) ∧
      ((∀ᶠ z in 𝓝 x, ρ z < 0 ↔ σ z < 0) → ∀ y ∈ V, 0 < a y) := by
  obtain ⟨a,ha,he⟩ := factor hr hs hk
  have hc : ContinuousAt a x := (show ContDiffAt ℝ k a x from
    Filter.Eventually.self_of_nhds ha).continuousAt
  have hv : ∀ᶠ y in 𝓝 x, ((∀ᶠ z in 𝓝 x, ρ z < 0 ↔ σ z < 0) → 0 < a y) := by
    by_cases h : ∀ᶠ z in 𝓝 x, ρ z < 0 ↔ σ z < 0
    · have hp := positive_factor hr.zero hr.regular hc he.self_of_nhds.1
        (he.mono fun _ h ↦ h.2) h
      filter_upwards [hc.eventually (lt_mem_nhds hp)] with _ hy using fun _ ↦ hy
    · exact Eventually.of_forall (fun _ h' ↦ (h h').elim)
  obtain ⟨V,hh,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hU (inter_mem ha (he.and hv)))
  exact ⟨V,a,hx,ho,fun _ hy ↦ (hh hy).1,fun _ hy ↦ (hh hy).2.1.contDiffWithinAt,
    fun _ hy ↦ (hh hy).2.2.1,fun h _ hy ↦ (hh hy).2.2.2 h⟩

end ANNS.ChapterIII.Defining
