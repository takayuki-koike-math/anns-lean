module

public import ANNSUedaBridge.RotationRegularPart

/-! # ANNS V.3.6. Continuity across the zero section by agreement on punctured transverse discs. -/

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
open Horizontal
namespace Data
variable (S : Data) {z w a : ℂ} {p : ℂ × ℂ} {ψ : S.Surface → ℝ}

variable {φ : Option ℂ → S.Surface → ℝ}
variable (h : DiscWeights.Weights (E := ℂ × ℂ) (S.divisor.complete S.compact.isClosed) univ φ)
include h

theorem regular_agrees (hp : p ∈ S.box a) : S.regular φ p = S.regularPart φ a p := by
  have hu := S.box_self hp.1
  let d := fun w : ℂ => (p.1,w)
  have hd : Tendsto d (𝓝[≠] p.2) (𝓝 p) :=
    ((show Continuous d by unfold d; fun_prop).continuousAt (x := p.2)).continuousWithinAt
  by_cases he : p.2 = 0
  · have h₁ := (S.regularPart_cont h hu).tendsto.comp hd
    have h₂ := (S.regularPart_cont h hp).tendsto.comp hd
    refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
    filter_upwards [hd.eventually ((S.open_box a).mem_nhds hp),
      hd.eventually ((S.open_box p.1).mem_nhds hu),self_mem_nhdsWithin] with w hwa hwz hw
    have hn : (d w).2 ≠ 0 := by change w ≠ 0; rw [← he]; exact hw
    exact (S.regularPart_eq h hwz hn).trans (S.regularPart_eq h hwa hn).symm
  exact (S.regularPart_eq h hu he).trans (S.regularPart_eq h hp he).symm

theorem regular_cont (hp : p ∈ S.window) : ContinuousAt (S.regular φ) p := by
  refine (S.regularPart_cont h (S.box_self hp)).congr ?_
  filter_upwards [(S.open_box p.1).mem_nhds (S.box_self hp)] with q hq
  exact (S.regular_agrees h hq).symm

end Data

end
end ANNS.ChapterIV.Suspension
