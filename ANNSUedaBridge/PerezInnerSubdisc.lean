module

public import ANNSUedaBridge.PerezInner
public import ANNSUedaBridge.PerezExternalTrace
public import ANNSUedaBridge.PerezSubdiscsChart
public import ANNS.ChapterIII.PerezQuadratic

/-! # Rotation of the external map of a smaller Siegel disk, before (265) -/

@[expose] public section
noncomputable section
open Set Metric
namespace ANNS.ChapterIII.Dynamics.Perez

variable {φ : ℂ → ℂ} {R r θ : ℝ} {f : OpenPartialHomeomorph ℂ ℂ} {K : Set ℂ}

theorem subdisc_invariant (hr : r < R) (hk : K = φ '' closedBall 0 r)
    (heq : ∀ w ∈ ball (0:ℂ) R, f (φ w) = φ (multiplier θ * w)) :
    f '' K = K := by
  have hm : ‖multiplier θ‖ = 1 := Circle.norm_coe (Circle.exp (2 * Real.pi * θ))
  have hb := closedBall_subset_ball (x := (0:ℂ)) hr
  rw [hk]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    refine ⟨multiplier θ * w,?_,(heq w (hb hw)).symm⟩
    rw [mem_closedBall_zero_iff,norm_mul,hm,one_mul]
    exact mem_closedBall_zero_iff.mp hw
  · rintro _ ⟨w,hw,rfl⟩
    have h : (multiplier θ)⁻¹ * w ∈ closedBall (0:ℂ) r := by
      rw [mem_closedBall_zero_iff,norm_mul,norm_inv,hm,inv_one,one_mul]
      exact mem_closedBall_zero_iff.mp hw
    refine ⟨_,⟨_,h,rfl⟩,?_⟩
    rw [heq _ (hb h),mul_inv_cancel_left₀ (multiplier_ne_zero θ)]

/-- The radius r is strictly inside the disk of linearization. The formula
is independent of the particular exterior coordinate and the representing
pair of analytic extensions. -/
theorem subdisc_rotation (hφ : AnalyticOnNhd ℂ φ (ball 0 R)) (hi : InjOn φ (ball 0 R))
    (hp : 0 < r) (hr : r < R) (hk : K = φ '' closedBall 0 r) (hs : K ⊆ f.source)
    (heq : ∀ w ∈ ball (0:ℂ) R, f (φ w) = φ (multiplier θ * w)) :
    f '' K = K ∧ ∀ h : OpenPartialHomeomorph ℂ ℂ, ExteriorHolomorphic K h →
      ∀ p : CirclePair, p.Represents f h → p.number = (θ : AddCircle (1:ℝ)) := by
  have hinv := subdisc_invariant hr hk heq
  refine ⟨hinv,?_⟩
  intro h hh p hrep
  obtain ⟨η,hη,hd,he,ha,hb⟩ := subdisc_chart hφ hi hp hr
  obtain ⟨s,hs',hext⟩ := hrep
  refine hh.inner_rotation hd (he.trans hk.symm) ha hb hs hinv ?_ p.front hs' hext p.positive
  intro z
  have hm : (r : ℂ) * z ∈ ball (0:ℂ) R := by
    rwa [mem_ball_zero_iff,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hp]
  rw [hη]
  change f (φ ((r : ℂ) * z)) = φ ((r : ℂ) * (multiplier θ * z))
  rw [heq _ hm,mul_left_comm]

end ANNS.ChapterIII.Dynamics.Perez
