module

public import ANNSUeda.Suspension.Contact

/-! # ANNS IV.7. III.3.10(i). A disc on which normalized iterates have a summable majorant. -/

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

namespace Koenigs

open Metric
variable {f : ℂ → ℂ} {d z : ℂ}

structure Disc (f : ℂ → ℂ) (d : ℂ) where
  fixed : f 0 = 0
  mult : deriv f 0 = d
  ne : d ≠ 0
  r : ℝ
  q : ℝ
  M : ℝ
  radius : 0 < r
  pos : 0 < q
  small : q < 1
  sq : q ^ 2 < ‖d‖
  bound : 0 < M
  hol : AnalyticOnNhd ℂ f (ball 0 r)
  shrink : ∀ z ∈ ball 0 r, ‖f z‖ ≤ q * ‖z‖
  quad : ∀ z ∈ ball 0 r, ‖f z - d * z‖ ≤ M * ‖z‖ ^ 2

theorem disc (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hd : deriv f 0 = d)
    (hn : d ≠ 0) (hs : ‖d‖ < 1) : Nonempty (Disc f d) := by
  have hp : 0 < ‖d‖ := norm_pos_iff.mpr hn
  obtain ⟨q,hq,hq'⟩ := exists_between
    ((Real.lt_sqrt hp.le).mpr (by nlinarith : ‖d‖^2 < ‖d‖))
  have hs' := Real.sq_sqrt hp.le
  have hqp := hp.trans hq
  have hm : q^2 < ‖d‖ := by nlinarith
  let H := dslope (dslope f 0) 0
  let M := ‖H 0‖ + 1
  have hb : 0 < M := by unfold M; positivity
  have h1 := (ha.dslope 0).continuousAt.norm.eventually (gt_mem_nhds
    (show ‖dslope f 0 0‖ < q by rwa [dslope_same,hd]))
  have h2 := ((ha.dslope 0).dslope 0).continuousAt.norm.eventually
    (gt_mem_nhds (show ‖H 0‖ < M by unfold M;linarith))
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and (h1.and h2))
  refine ⟨⟨h0,hd,hn,r,q,M,hr,hqp,by nlinarith,hm,hb,fun _ h => (he h).1,?_,?_⟩⟩
  · intro z hz
    have a : ‖dslope f 0 z‖ < q := (he hz).2.1
    have e := Jet.slope f z
    rw [h0,sub_zero] at e
    rw [← e,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right a.le (norm_nonneg _)
  · intro z hz
    have a : ‖H z‖ < M := (he hz).2.2
    have e := Jet.slope f z
    rw [h0,sub_zero] at e
    have u : z * H z = dslope f 0 z - d := by
      unfold H
      rw [Jet.slope,dslope_same,hd]
    have k : f z - d * z = H z * z^2 := by rw [← e]; linear_combination -z * u
    rw [k,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right a.le (sq_nonneg _)

end Koenigs

end
end ANNS.ChapterIV.Suspension
