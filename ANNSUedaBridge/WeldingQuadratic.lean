module

public import ANNSUedaBridge.WeldingUniformization
public import ANNSUedaBridge.QuadraticBrjuno

/-! # ANNS III.3.11. Quadratic univalence and the boundary estimate. -/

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

variable {P F G : ℂ → ℂ}

variable {θ : ℝ}

theorem polynomial_inj (θ : ℝ) : InjOn (Quadratic.family θ) (ball 0 (1/2)) := by
  intro x hx y hy e
  have t : (x-y)*(rot θ + (x+y)) = 0 := by
    rw [show (x-y)*(rot θ + (x+y)) = Quadratic.family θ x - Quadratic.family θ y by
      unfold Quadratic.family; ring, e, sub_self]
  rcases mul_eq_zero.mp t with b|b
  · exact sub_eq_zero.mp b
  have q : ‖x+y‖ < 1 := by
    have h := norm_add_le x y
    linarith [mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy]
  rw [show x+y = -rot θ from eq_neg_of_add_eq_zero_right b, norm_neg, rot_norm] at q
  exact (lt_irrefl _ q).elim

theorem polynomial_hol (θ : ℝ) (U : Set ℂ) : AnalyticOnNhd ℂ (Quadratic.family θ) U := by
  intro z _
  unfold Quadratic.family
  fun_prop

theorem boundary_bound (p : DiffContOnCl ℂ f (ball 0 1)) (q : ∀ z ∈ rim, ‖f z‖ ≤ r)
    (hx : x ∈ inside) : ‖f x‖ ≤ r := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball p
  · rw [frontier_ball _ one_ne_zero]
    exact fun z hz => q z (by simpa [mem_sphere,dist_zero_right,rim] using hz)
  rwa [closure_ball _ one_ne_zero,← inside_ball]

theorem quadratic_chart (p : DiffContOnCl ℂ f (ball 0 1))
    (q : ∀ z ∈ rim, ‖f z‖ ≤ 1/5)
    (e : (Quadratic.family θ ∘ f) =ᶠ[𝓝 0] (f ∘ rotBy (rot θ))) :
    RotationChart f (Quadratic.family θ) (rot θ) (ball 0 (1/2)) :=
  RotationChart.of_germ p (rot_norm _) isOpen_ball
    (fun _ hz => mem_ball_zero_iff.mpr ((boundary_bound p q hz).trans_lt (by norm_num)))
    (polynomial_hol θ _) (polynomial_inj θ) e

end Welding
end
end ANNS.ChapterIII.Dynamics
