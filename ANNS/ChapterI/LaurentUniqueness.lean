module

public import ANNS.ChapterI.HolomorphicDifference

/-! # Exercise I.6. Uniqueness and the warning on analytic continuation in I.9.1 -/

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

variable {r R : ℝ} {f g h : ℂ → ℂ}

theorem unique_normalization (hr : 0<r) (hrR : r<R)
    (hf : DifferentiableOn ℂ f (annulus r R))
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hh : DifferentiableOn ℂ h (ball 0 r⁻¹))
    (h0 : h 0=0) (he : ∀ z ∈ annulus r R, g z+h z⁻¹=f z) :
    EqOn (AnnularCauchy.inner r R f) g (ball 0 R) ∧ EqOn (outer r R f) h (ball 0 r⁻¹) := by
  let u : Pair .hol r R := (sec (AnnularCauchy.inner r R f-g) (fun _ hz ↦
    ((inner_holomorphic hr hrR hf).sub hg).differentiableAt (isOpen_ball.mem_nhds hz)),
    sec (h-outer r R f) (fun _ hz ↦
    (hh.sub (outer_holomorphic hr hrR hf)).differentiableAt (isOpen_ball.mem_nhds hz)))
  have hu : u ∈ LinearMap.ker (delta .hol hr R) := by
    rw [mem_ker]
    intro z
    change AnnularCauchy.inner r R f z-g z=h (z:ℂ)⁻¹-outer r R f (z:ℂ)⁻¹
    linear_combination AnnularCauchy.split hr hrR hf z.property - he z z.property
  obtain ⟨c,hc⟩ := (diagonal (by intro e;cases e) hr hrR u).mp hu
  have hz := congrArg (fun v : Pair .hol r R ↦ v.2.val ⟨0,mem_ball_self (inv_pos.mpr hr)⟩) hc
  change h 0-outer r R f 0=c at hz
  rw [h0,outer_zero,sub_zero] at hz
  subst c
  exact ⟨fun z hz ↦ sub_eq_zero.mp (congrArg (fun v : Pair .hol r R ↦ v.1.val ⟨z,hz⟩) hc),
    fun w hw ↦ (sub_eq_zero.mp (congrArg (fun v : Pair .hol r R ↦ v.2.val ⟨w,hw⟩) hc)).symm⟩

theorem neither_continues (hr : 0<r) (hrR : r<R) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (annulus r R) ∧
      ∀ z ∈ annulus r R, AnnularCauchy.inner r R f z ≠ f z ∧ outer r R f z⁻¹ ≠ f z := by
  let f (z : ℂ) := 1+z⁻¹
  have hf : DifferentiableOn ℂ f (annulus r R) := fun z hz ↦
    ((differentiableAt_const _).add (differentiableAt_id.inv
      (norm_pos_iff.mp (hr.trans hz.1)))).differentiableWithinAt
  obtain ⟨hg,hh⟩ := unique_normalization hr hrR hf (g:=fun _ ↦ 1) (h:=id)
    (differentiableOn_const _) differentiableOn_id rfl (fun _ _ ↦ rfl)
  refine ⟨f,hf,fun z hz ↦ ?_⟩
  rw [hg (show z ∈ ball (0:ℂ) R by rw [mem_ball,dist_zero_right];exact hz.2),hh (inv_mem_disc hr hz.1)]
  simp [f,norm_pos_iff.mp (hr.trans hz.1)]

end ANNS.SphereDifference
