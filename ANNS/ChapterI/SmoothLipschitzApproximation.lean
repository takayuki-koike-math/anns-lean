module

public import ANNS.ChapterI.SmoothLipschitzCones
public import ANNS.ChapterI.SmoothLipschitzEnvelope

/-! # Lipschitz-preserving smooth approximation on a compact set in a Hilbert space

Smooth the distance cones at a finite net, then smooth their minimum. Values off the compact set are arbitrary.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.SmoothLipschitz
open Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L ε : ℝ} {K : Set E} {f : E → ℝ}

theorem approximate (hK : IsCompact K) (hL : 0 < L)
    (hf : ∀ x ∈ K,∀ y ∈ K,f x ≤ f y + L * dist x y) (he : 0 < ε) :
    ∃ u : E → ℝ,Good L u ∧ ∀ x ∈ K,f x ≤ u x ∧ u x ≤ f x + ε := by
  rcases K.eq_empty_or_nonempty with h|⟨x₀,h₀⟩
  · exact ⟨fun _ ↦ 0,⟨contDiff_const,fun x y ↦ by simp [mul_nonneg hL.le dist_nonneg]⟩,
      by simp [h]⟩
  let d := ε / (8*L)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * (8*L) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨t,ht,hc⟩ := hK.elim_nhds_subcover (fun y ↦ Metric.ball y d)
    (fun _ _ ↦ Metric.ball_mem_nhds _ hd)
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hc h₀)
  let cone := fun y x ↦ f y + L * rounded d (x-y)
  obtain ⟨g,hg,hl,hr⟩ := finite_envelope t ⟨i,hi⟩ cone (fun _ _ ↦ good_cone hd hL.le _ _)
    (half_pos he)
  refine ⟨g,hg,fun x hx ↦ ?_⟩
  constructor
  · obtain ⟨j,hj,h⟩ := hl x
    refine (hf x hx j (ht j hj)).trans (le_trans ?_ h)
    rw [dist_eq_norm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (rounded_bounds hd (x-j)).1 hL.le)
  · obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (hc hx)
    have h₁ := hf j (ht j hj) x hx
    rw [dist_comm] at h₁
    have h₂ := (rounded_bounds hd (x-j)).2
    rw [← dist_eq_norm] at h₂
    apply (hr x j hj).trans
    unfold cone
    linarith [mul_le_mul_of_nonneg_left h₂ hL.le,
      mul_lt_mul_of_pos_left (Metric.mem_ball.mp h) hL]

end ANNS.SmoothLipschitz
