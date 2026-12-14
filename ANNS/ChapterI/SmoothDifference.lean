module

public import ANNS.ChapterI.SphereGluing
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Exercise I.6. Smooth splitting by a cut-off, including the point at infinity -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

open Metric Complex
open ANNS.AnnularCauchy
open scoped ContDiff
namespace ANNS.SphereDifference

variable {r R : ℝ} {f : ℂ → ℂ}

def cut (b : ContDiffBump (0:ℂ)) (z : ℂ) := (b z : ℂ)

theorem cut_smooth (b : ContDiffBump (0:ℂ)) : ContDiff ℝ ∞ (cut b) :=
  Complex.ofRealCLM.contDiff.comp b.contDiff

theorem cut_one (b : ContDiffBump (0:ℂ)) {z : ℂ} (hz : ‖z‖<b.rIn) : cut b z=1 := by
  have hh : z ∈ closedBall (0:ℂ) b.rIn := by rw [mem_closedBall,dist_zero_right];exact hz.le
  simp [cut,b.one_of_mem_closedBall hh]

theorem cut_zero (b : ContDiffBump (0:ℂ)) {z : ℂ} (hz : b.rOut<‖z‖) : cut b z=0 := by
  simp [cut,b.zero_of_le_dist (show b.rOut ≤ dist z 0 by rw [dist_zero_right];exact hz.le)]

def cutW (b : ContDiffBump (0:ℂ)) (f : ℂ → ℂ) (w : ℂ) :=
  if w=0 then 0 else cut b w⁻¹ * f w⁻¹

theorem cutW_zero (b : ContDiffBump (0:ℂ)) (f : ℂ → ℂ) :
    cutW b f =ᶠ[𝓝 0] fun _ ↦ 0 := by
  filter_upwards [ball_mem_nhds (0:ℂ) (inv_pos.mpr b.rOut_pos)] with w hw
  by_cases hn : w=0
  · simp [cutW,hn]
  simp [cutW,hn,cut_zero b (inv_mem_exterior b.rOut_pos hw hn)]

theorem cutZ_smooth (b : ContDiffBump (0:ℂ)) (ha : r<b.rIn)
    (hf : ∀ z ∈ annulus r R, ContDiffAt ℝ ∞ f z) :
    ∀ z ∈ ball (0:ℂ) R, ContDiffAt ℝ ∞ (fun x ↦ (cut b x-1)*f x) z := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  by_cases hs : r < ‖z‖
  · exact ((cut_smooth b).contDiffAt.sub contDiffAt_const).mul (hf _ ⟨hs,hz⟩)
  have hu := (le_of_not_gt hs).trans_lt ha
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [(continuous_norm.tendsto _).eventually (gt_mem_nhds hu)] with w hw
  simp [cut_one b (show ‖w‖<b.rIn from hw)]

theorem cutW_smooth (hr : 0<r) (b : ContDiffBump (0:ℂ)) (hb : b.rOut<R)
    (hf : ∀ z ∈ annulus r R, ContDiffAt ℝ ∞ f z) :
    ∀ w ∈ ball (0:ℂ) r⁻¹, ContDiffAt ℝ ∞ (cutW b f) w := by
  intro w hw
  by_cases hn : w=0
  · subst w
    exact contDiffAt_const.congr_of_eventuallyEq (cutW_zero b f)
  have hz := inv_mem_exterior hr hw hn
  have hd : ContDiffAt ℝ ∞ (fun z ↦ cut b z * f z) w⁻¹ := by
    by_cases hm : ‖w⁻¹‖<R
    · exact (cut_smooth b).contDiffAt.mul (hf _ ⟨hz,hm⟩)
    have hu := hb.trans_le (le_of_not_gt hm)
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(continuous_norm.tendsto _).eventually (lt_mem_nhds hu)] with z hs
    simp [cut_zero b (show b.rOut<‖z‖ from hs)]
  apply (hd.comp w (contDiffAt_id.inv hn)).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hn] with v hv
  simp [cutW,show v ≠ 0 from hv]

theorem smooth_surjective (hr : 0<r) (h : r<R) : Surjective (delta .smooth hr R) := by
  intro u
  obtain ⟨f,hf,ef⟩ := u.property
  obtain ⟨s,hs,hs'⟩ := exists_between h
  obtain ⟨t,ht,ht'⟩ := exists_between hs'
  let b : ContDiffBump (0:ℂ) := ⟨s,t,hr.trans hs,ht⟩
  refine ⟨(sec (k:=.smooth) _ (cutZ_smooth b hs hf),sec (k:=.smooth) _ (cutW_smooth hr b ht' hf)),
    Subtype.ext (funext fun z ↦ ?_)⟩
  change -((cut b z-1)*f z)+cutW b f (z:ℂ)⁻¹=u.val z
  have hn := norm_pos_iff.mp (hr.trans z.property.1)
  rw [cutW,ite_eq_right (inv_ne_zero hn),inv_inv,ef]
  ring

theorem smooth_cokernel (hr : 0<r) (h : r<R) :
    Subsingleton (space .smooth (annulus r R) ⧸ LinearMap.range (delta .smooth hr R)) :=
  Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr (smooth_surjective hr h))

end ANNS.SphereDifference
