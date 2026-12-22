module

public import ANNS.ChapterIII.LogCoordinateChange

/-! # ANNS III.2.102. The two logarithmic comparisons, including biholomorphic chart invariance -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

variable [NormedSpace ℂ E] [NormedSpace ℂ F] {f : E → F} {g : F → E} {w : F → WithBot ℝ}

theorem Rate.precomp (hw : Rate w (f x) c) (hc : 0 ≤ c) (hf : DifferentiableAt ℂ f x)
    (hi : ∀ᶠ y in 𝓝 x,g (f y) = y) : Rate (w ∘ f) x c := by
  obtain ⟨K,hK⟩ := hw
  obtain ⟨B,hB⟩ := log_bound hf hi
  refine ⟨c*B+K,?_⟩
  filter_upwards [hB,(punctured hf hi).eventually hK] with y hy hy'
  refine hy'.trans (WithBot.coe_le_coe.mpr ?_)
  rw [← add_assoc,← mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hy hc) _

theorem coordinate_change (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g (f x))
    (hi : ∀ᶠ y in 𝓝 x,g (f y) = y) (hj : ∀ᶠ z in 𝓝 (f x), f (g z) = z)
    (he : ∀ᶠ y in 𝓝 x, u y = w (f y)) :
    rates u x = rates w (f x) := by
  apply Set.ext
  intro c
  refine and_congr_right fun hc ↦ ⟨fun h ↦ ?_,fun h ↦ ?_⟩
  · have h' : Rate u (g (f x)) c := hi.self_of_nhds.symm ▸ h
    apply (h'.precomp hc hg hj).congr
    filter_upwards [hj.filter_mono nhdsWithin_le_nhds,
      (punctured hg hj).eventually (show ∀ᶠ a in 𝓝[≠] (g (f x)), u a = w (f a) by
        rw [hi.self_of_nhds]; exact he.filter_mono nhdsWithin_le_nhds)] with y hy hy'
    exact hy'.trans (congrArg w hy)
  · exact (h.precomp hc hf hi).congr
      (he.mono (fun _ hy ↦ hy.symm) |>.filter_mono nhdsWithin_le_nhds)

theorem invariant (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g (f x))
    (hi : ∀ᶠ y in 𝓝 x,g (f y) = y) (hj : ∀ᶠ z in 𝓝 (f x), f (g z) = z)
    (he : ∀ᶠ y in 𝓝 x, u y = w (f y)) :
    number u x = number w (f x) :=
  congrArg sSup (coordinate_change hf hg hi hj he)

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
