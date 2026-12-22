module

public import ANNSUedaBridge.FlowDisc

/-! # ANNS V.3.6. A strictly interior family except at the earliest failed passage. -/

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

def graph (L : ℝ) (z w : ℂ) (p : ℂ × ℝ) :=
  tangent L z w p.1 - p.2*Complex.I

theorem graph_self (hw : w ≠ 0) : graph L z w (w,0) = z := by
  simp [graph,tangent_self hw]

theorem graph_cont {y : ℂ} {s : ℝ} (ha : AnalyticAt ℂ (tangent L z w) y) :
    ContinuousAt (graph L z w) (y,s) := by
  have hc := ha.continuousAt
  unfold graph
  fun_prop

theorem graph_lower (n : ℕ) (hw : w ≠ 0) {p : ℂ × ℝ} (hp : p.1 ≠ 0)
    (hs : 0 ≤ p.2) (he : p ≠ (w,0)) :
    S.score L n (graph L z w p) p.1 < S.score L n z w := by
  rw [graph,S.tangent_score n hw hp]
  rcases hs.eq_or_lt with hz|hz
  · have hn : p.1 ≠ w := fun h => he (Prod.ext h hz.symm)
    rw [← hz,sub_zero]
    exact sub_lt_self _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  exact lt_of_lt_of_le (sub_lt_self _ hz) (sub_le_self _ (sq_nonneg _))

def liftGraph (n : ℕ) (L : ℝ) (z w : ℂ) (p : ℂ × ℝ) :=
  S.point (graph L z w p,S.orbit n p.1)

theorem lift_regular {p : ℂ × ℝ}
    (ht : AnalyticAt ℂ (tangent L z w) p.1) (ha : S.Admits n p.1)
    (hx : graph L z w p ∈ S.strip) :
    ContinuousAt (S.liftGraph n L z w) p ∧
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (fun y : ℂ => S.liftGraph n L z w (y,p.2)) p.1 := by
  have hc := S.point_hol (p := (graph L z w p,S.orbit n p.1)) ⟨hx,ha _ le_rfl⟩
  have hv : ContinuousAt (fun t : ℂ × ℝ => (graph L z w t,S.orbit n t.1)) p :=
    (graph_cont (s := p.2) ht).prodMk (ha.analytic.continuousAt.comp continuousAt_fst)
  have hd : ContDiffAt ℂ ∞ (fun y : ℂ => (graph L z w (y,p.2),S.orbit n y)) p.1 :=
    (ht.sub (analyticAt_const (v := (p.2:ℂ)*Complex.I))).contDiffAt.prodMk ha.analytic.contDiffAt
  exact ⟨hc.continuousAt.comp (x := p) hv,hc.comp p.1 hd.contMDiffAt⟩

end Data

end
end ANNS.ChapterIV.Suspension
