module

public import ANNSUedaBridge.RotationPeak

/-! # ANNS V.3.6. The logarithmic pole of the horizontal maximum. -/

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

theorem log_pole : LogPole (S.profile (φ none)) := by
  let R := fun z : ℂ => S.regular φ (z,0)
  have hr (z : ℂ) (hz : z ∈ rect 0 0) : ContinuousAt (S.regular φ) (z,0) := by
    refine S.regular_cont h (S.middle ?_)
    exact S.contains (level hz).ge ((level hz).le.trans S.upper.le)
  have hc : ContinuousOn R (rect 0 0) := fun z hz =>
    ((hr z hz).comp (f := fun t : ℂ => (t,(0:ℂ))) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨z,hz,hm⟩ :=
    (rect_compact 0 0).exists_isMaxOn (rect_nonempty le_rfl) hc
  have hw : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ∈ S.f.source ∧ w ≠ 0 :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (S.f.open_source.mem_nhds S.germ.zero))
      self_mem_nhdsWithin
  refine ⟨R z,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    have hd : ContinuousAt (fun w => S.regular φ (z,w)) (0:ℂ) :=
      (hr z hz).comp (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [hw,mem_nhdsWithin_of_mem_nhds
      (hd.eventually (lt_mem_nhds hb))] with w ha he
    exact lt_of_lt_of_le he ((S.profile_max h ha.1 ha.2).2 z hz)
  intro b hb
  have hu : ∀ᶠ w in 𝓝 (0:ℂ), ∀ y ∈ rect 0 0, S.regular φ (y,w) < b := by
    apply tube (rect_compact 0 0)
    intro y hy
    have ht : ContinuousAt (fun p : ℂ × ℂ => S.regular φ (p.2,p.1)) (0,y) :=
      (hr y hy).comp (x := (0,y)) (f := @Prod.swap ℂ ℂ) (g := S.regular φ)
        continuous_swap.continuousAt
    exact ht.eventually (gt_mem_nhds (lt_of_le_of_lt (hm hy) hb))
  filter_upwards [hw,mem_nhdsWithin_of_mem_nhds hu] with w ha he
  obtain ⟨y,hy,he'⟩ := (S.profile_max h ha.1 ha.2).1
  exact he'.symm.trans_lt (he y hy)

end Data

end
end ANNS.ChapterIV.Suspension
