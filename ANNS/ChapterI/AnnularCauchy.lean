module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Tactic

/-! # I.9.1. Moving the circle without crossing the pole -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

open Metric Complex
namespace ANNS.AnnularCauchy

def annulus (r R : ℝ) := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}

theorem annulus_open (r R : ℝ) : IsOpen (annulus r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

def cauchy (f : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * (∮ ζ in C(0,a), (ζ-z)⁻¹ • f ζ)

variable {r R a b : ℝ} {f : ℂ → ℂ} {z : ℂ}

theorem circle_continuous (hf : DifferentiableOn ℂ f (annulus r R)) (ha : a ∈ Ioo r R) :
    ContinuousOn f (sphere 0 a) := by
  apply hf.continuousOn.mono
  intro u hu
  rw [mem_sphere,dist_zero_right] at hu
  exact ⟨hu.symm ▸ ha.1,hu.symm ▸ ha.2⟩

theorem cauchy_differentiable (ha : 0 ≤ a) (hf : ContinuousOn f (sphere 0 a)) (hz : ‖z‖ ≠ a) :
    DifferentiableAt ℂ (cauchy f a) z := by
  have hn : z ∉ sphere (0 : ℂ) |a| := by rwa [mem_sphere,dist_zero_right,abs_of_nonneg ha]
  exact (differentiableAt_const _).mul
    (Complex.hasDerivAt_circleIntegral_sub_inv_smul (hf.circleIntegrable ha) hn).differentiableAt

theorem contour_move (hr : 0<r) (hf : DifferentiableOn ℂ f (annulus r R))
    (ha : a ∈ Ioo r R) (hb : b ∈ Ioo r R) (hab : a ≤ b) :
    (∮ ζ in C(0,b),f ζ)=(∮ ζ in C(0,a),f ζ) := by
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (hr.trans ha.1) hab (countable_empty)
  · refine hf.continuousOn.mono fun u hu ↦ ?_
    rw [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt] at hu
    exact ⟨ha.1.trans_le hu.2,hu.1.trans_lt hb.2⟩
  · intro u hu
    have h := hu.1
    rw [Set.mem_sdiff,mem_ball,mem_closedBall,dist_zero_right,not_le] at h
    exact hf.differentiableAt ((annulus_open r R).mem_nhds
      ⟨ha.1.trans h.2,h.1.trans hb.2⟩)

theorem cauchy_move_le (hr : 0<r) (hf : DifferentiableOn ℂ f (annulus r R))
    (ha : a ∈ Ioo r R) (hb : b ∈ Ioo r R) (hab : a ≤ b)
    (hz : ‖z‖ < a ∨ b < ‖z‖) : cauchy f a z=cauchy f b z := by
  let g (u : ℂ) := (u-z)⁻¹ • f u
  have hd (u : ℂ) (hu : a ≤ ‖u‖) (hu' : ‖u‖ ≤ b) : DifferentiableAt ℂ g u := by
    have hn : u-z ≠ 0 := sub_ne_zero.mpr (by
      intro he;subst u
      exact hz.elim (not_lt_of_ge hu) (not_lt_of_ge hu'))
    exact ((differentiableAt_id.sub_const z).inv hn).smul
      (hf.differentiableAt ((annulus_open _ _).mem_nhds ⟨ha.1.trans_le hu,hu'.trans_lt hb.2⟩))
  have he : (∮ u in C(0,b),g u)=(∮ u in C(0,a),g u) := by
    apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      (hr.trans ha.1) hab countable_empty
    · intro u hu
      rw [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt] at hu
      exact (hd _ hu.2 hu.1).continuousAt.continuousWithinAt
    · intro u hu
      have h := hu.1
      rw [Set.mem_sdiff,mem_ball,mem_closedBall,dist_zero_right,not_le] at h
      exact hd _ h.2.le h.1.le
  exact congrArg ((2 * Real.pi * I)⁻¹ * ·) he.symm

theorem cauchy_move (hr : 0<r) (hf : DifferentiableOn ℂ f (annulus r R))
    (ha : a ∈ Ioo r R) (hb : b ∈ Ioo r R)
    (hz : (‖z‖ < a ∧ ‖z‖ < b) ∨ (a < ‖z‖ ∧ b < ‖z‖)) : cauchy f a z=cauchy f b z := by
  rcases le_total a b with h|h
  · exact cauchy_move_le hr hf ha hb h (hz.imp And.left And.right)
  · exact (cauchy_move_le hr hf hb ha h (hz.imp And.right And.left)).symm

end ANNS.AnnularCauchy
