module

public import ANNSUedaBridge.WeldingLineLimit

/-! # ANNS III.3.11. Green's identity without assuming pointwise boundary values. -/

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

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate Interval
variable {p q p₁ p₂ q₁ q₂ : ℝ}

theorem zero_green (hr : 0 < r) (s : tsupport F ⊆ ball (0:ℂ) r)
    (a : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℝ F z) (b : Integrable (CR₂ F))
    (w : ∀ z, ‖F z‖ ≤ B) (j : ∀ p, NoJump F p) :
    (∫ z, CR₂ F z) = 0 := by
  have h (z : ℂ) (v : r ≤ ‖z‖) : z ∉ tsupport F :=
    fun m => v.not_gt (mem_ball_zero_iff.mp (s m))
  have e (z : ℂ) (v : r ≤ ‖z‖) : F z = 0 :=
    by_contra fun m => h z v (subset_tsupport F m)
  have i : Integrable (toSeam F) := b.const_mul _
  have k (z : ℂ) (v : r ≤ ‖z‖) : toSeam F z = 0 := by
    rw [toSeam,CR₂_support F z (h z v),mul_zero]
  have l := horizontal_limit hr (fun z u => (a z u).continuousAt) w j
  have y := tendsto_nhds_unique (two_boxes_limit i k) (l.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact two_boxes_boundary ht.1 ht.2 e a i))
  unfold toSeam at y
  rw [integral_const_mul] at y
  exact (mul_eq_zero.mp y).resolve_left Complex.I_ne_zero

end Welding
end
end ANNS.ChapterIII.Dynamics
