module

public import ANNSUeda.Suspension.ContractionIterate

/-! # ANNS IV.7. III.3.10(i). Passing to a normalized holomorphic Schröder coordinate. -/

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

/-- The sum of the successive differences of the normalized iterates. -/
def phi (f : ℂ → ℂ) (d : ℂ) (z : ℂ) : ℂ := (∑' n, step f d n z) + z

namespace Disc
variable (D : Disc f d)

theorem uniform : TendstoUniformlyOn (seq f d) (phi f d) atTop (ball 0 D.r) := by
  have h := tendstoUniformlyOn_tsum_nat (f := step f d) (s := ball 0 D.r)
    D.summable (fun n _ hz => D.step_bound n hz)
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn
  intro w hw
  have he : (∑ i ∈ Finset.range n,step f d i w) = seq f d n w - w := by
    simpa only [step,show seq f d 0 w = w by simp [seq]]
      using Finset.sum_range_sub (fun k => seq f d k w) n
  have hh := hn w hw
  rw [he] at hh
  rw [← dist_add_right _ _ w,sub_add_cancel] at hh
  exact hh

theorem local_limit : TendstoLocallyUniformlyOn (seq f d) (phi f d) atTop (ball 0 D.r) :=
  D.uniform.tendstoLocallyUniformlyOn

theorem limit (hz : z ∈ ball 0 D.r) :
    Tendsto (fun n => seq f d n z) atTop (𝓝 (phi f d z)) :=
  D.uniform.tendsto_at hz

include D in
theorem analytic : AnalyticAt ℂ (phi f d) 0 :=
  (D.local_limit.differentiableOn (Eventually.of_forall D.regular)
    isOpen_ball).analyticAt (ball_mem_nhds _ D.radius)

include D in
theorem at_zero : phi f d 0 = 0 := by
  apply tendsto_nhds_unique (D.limit (mem_ball_self D.radius))
  simp only [D.value]
  exact tendsto_const_nhds

include D in
theorem first : deriv (phi f d) 0 = 1 := by
  have h := (D.local_limit.deriv (Eventually.of_forall D.regular) isOpen_ball).tendsto_at
    (mem_ball_self D.radius)
  apply tendsto_nhds_unique h
  simp only [Function.comp_apply,D.deriv_one]
  exact tendsto_const_nhds

theorem conjugacy (hz : z ∈ ball 0 D.r) : phi f d (f z) = d * phi f d z := by
  apply tendsto_nhds_unique (D.limit (D.inside hz))
  have e : (fun n => seq f d n (f z)) = fun n => d * seq f d (n+1) z := by
    ext n
    rw [seq,seq,iterate_succ_apply,pow_succ]
    have hn := D.ne
    field_simp
  rw [e]
  exact tendsto_const_nhds.mul ((D.limit hz).comp (tendsto_add_atTop_nat 1))

end Disc

end Koenigs

end
end ANNS.ChapterIV.Suspension
