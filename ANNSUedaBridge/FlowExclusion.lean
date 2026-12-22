module

public import ANNSUedaBridge.FlowContact

/-! # ANNS V.3.6. An early failure contradicts local pseudoconvexity. -/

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
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
open Real

variable {S}

theorem First.contact (hf : S.First U R L n z w) (he : S.Exit U R n z w)
    (h : S.Core U R) (hc : S.Controlled U) (hb : ‖w‖ < R) :
    Discs (ℂ × ℂ) U (S.liftGraph n L z w) w := by
  have hω := hf.admits he h hc
  have ht := tangent_analytic L z he.ne
  have hg : ContinuousAt (graph L z w) (w,0) := graph_cont ht
  have hi : ContinuousAt (fun p : ℂ × ℝ => S.time n (graph L z w p)) (w,0) :=
    continuousAt_const.add (Complex.continuous_im.continuousAt.comp hg)
  have ha : ∀ᶠ p in 𝓝 (w,(0:ℝ)), graph L z w p ∈ S.strip :=
    hg.eventually (S.open_strip.mem_nhds (by rw [graph_self he.ne]; exact S.row_strip he.row))
  have hj : ∀ᶠ p in 𝓝 (w,(0:ℝ)), 0 < S.time n (graph L z w p) :=
    hi.eventually (lt_mem_nhds (by dsimp only; rw [graph_self he.ne]; exact he.positive h))
  have hw : ∀ᶠ v in 𝓝 w, v ≠ 0 ∧ ‖v‖ < R :=
    (eventually_ne_nhds he.ne).and (continuous_norm.continuousAt.eventually (gt_mem_nhds hb))
  have hq : ContinuousAt (@Prod.fst ℂ ℝ) (w,0) := continuousAt_fst
  filter_upwards [ha,hj,hq.eventually hw,hq.eventually hω.near,
    hq.eventually ht.eventually_analyticAt] with p h₁ h₂ h₃ h₄ h₅
  have j := S.lift_regular h₅ h₄ h₁
  exact ⟨j.1,j.2,fun hs hn => hf.cross h₁ h₂.le h₃.1 h₃.2.le h₄
    (S.graph_lower n he.ne h₃.1 hs hn)⟩

theorem First.exclude (hf : S.First U R L n z w) (he : S.Exit U R n z w)
    (h : S.Core U R) (hc : S.Controlled U) (ho : Local (ℂ × ℂ) U) :
    R ≤ ‖w‖ := by
  by_contra! hb
  have hp := ho.continuity (hf.contact he h hc hb)
  rw [liftGraph,graph_self he.ne] at hp
  exact he.fails ⟨hf.admits he h hc,hp⟩

end Data

end
end ANNS.ChapterIV.Suspension
