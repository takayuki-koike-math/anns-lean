module

public import ANNSUedaBridge.WeldingReciprocal

/-! # ANNS III.3.11. Comparing an omitted value with a boundary value. -/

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

variable {c q s : ℝ → ℂ} {t : ℝ}

theorem min_sphere {R : ℝ} (t : 0 < R) (h : DifferentiableOn ℂ g (closedBall x R))
    (p : ∀ z ∈ closedBall x R, g z ≠ a) :
    ∃ y ∈ sphere x R, ‖g y-a‖ ≤ ‖g x-a‖ := by
  have w : DifferentiableOn ℂ (fun z => (g z-a)⁻¹) (closure (ball x R)) := by
    rw [closure_ball x t.ne']
    exact (h.sub_const a).inv (fun z hz => sub_ne_zero.mpr (p z hz))
  obtain ⟨y,v,m⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨x,mem_ball_self t⟩ w.diffContOnCl
  rw [frontier_ball x t.ne'] at v
  have l : ‖(g x-a)⁻¹‖ ≤ ‖(g y-a)⁻¹‖ := m (subset_closure (mem_ball_self t))
  rw [norm_inv,norm_inv] at l
  exact ⟨y,v,(inv_le_inv₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (p x
    (mem_closedBall_self t.le)))) (norm_pos_iff.mpr
    (sub_ne_zero.mpr (p y (sphere_subset_closedBall v))))).mp l⟩

def depart (y b : ℂ) (t : ℝ) : ℂ := (1+t*b)*y

theorem depart_mem (hy : y ∈ rim) (hb : 0 < b.re) (ht : 0 < t)
    (h : z ∈ closedBall (depart y b t) (t * (b.re/2))) : 1 < ‖z‖ := by
  have a : 1+t*b.re ≤ ‖depart y b t‖ := by
    rw [depart,norm_mul,show ‖y‖ = 1 from hy,mul_one]
    convert Complex.re_le_norm (1+t*b) using 1
    simp
  rw [mem_closedBall,dist_eq_norm,norm_sub_rev] at h
  linarith [norm_sub_norm_le (depart y b t) z,mul_pos ht hb]

end Welding
end
end ANNS.ChapterIII.Dynamics
