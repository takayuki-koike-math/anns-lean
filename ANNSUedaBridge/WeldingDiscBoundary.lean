module

public import ANNSUedaBridge.WeldingBoundaryEstimate

/-! # ANNS III.3.11. Boundary differentiability on a closed disk. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

theorem inside_poles (hx : x ∈ rim) :
    Poles (ball 0 1) x (fun t => (1+(t:ℂ))*x) := by
  intro t ht _
  rw [closure_ball _ one_ne_zero,← inside_ball]
  have e : ‖x‖ = 1 := hx
  constructor
  · rw [show x - (1+(t:ℂ))*x = -(t:ℂ)*x by ring,norm_mul,norm_neg,
      Complex.norm_of_nonneg ht.le,e,mul_one]
  intro z hz
  have q := norm_sub_norm_le ((1+(t:ℂ))*x) z
  have a : ‖1+(t:ℂ)‖ = 1+t := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity : 0 ≤ 1+t)]
  rw [norm_sub_rev,norm_mul,e,mul_one,a] at q
  change t ≤ ‖z-(1+(t:ℂ))*x‖
  linarith [show ‖z‖ ≤ 1 from hz]

theorem derivative_inside (h : DiffContOnCl ℂ f (ball 0 1)) (hx : x ∈ rim)
    (q : HasDerivWithinAt f d rim x) : HasDerivWithinAt f d inside x := by
  have v : HasDerivWithinAt f d (frontier (ball (0:ℂ) 1)) x := by
    rwa [frontier_ball _ one_ne_zero,← rim_sphere]
  have r := derivative_up_to isBounded_ball h (inside_poles hx) v
  rwa [closure_ball _ one_ne_zero,← inside_ball] at r

theorem Loop.inner (p : Loop f) (h : DiffContOnCl ℂ f (ball 0 1)) :
    Immersed f inside := by
  intro z hz
  obtain ⟨d,n,k⟩ := p.immersion z hz
  exact ⟨d,n,derivative_inside h hz k⟩

theorem Loop.closed_disc (p : Loop f) (h : DiffContOnCl ℂ f (ball 0 1)) :
    DifferentiableOn ℂ f inside := by
  intro z hz
  rcases (show ‖z‖ ≤ 1 from hz).eq_or_lt with a|a
  · obtain ⟨_,_,s⟩ := p.inner h z a
    exact s.differentiableWithinAt
  exact (h.differentiableOn.differentiableAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr a))).differentiableWithinAt

end Welding
end
end ANNS.ChapterIII.Dynamics
