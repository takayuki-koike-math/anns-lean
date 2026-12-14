module

public import ANNS.ChapterI.TorusCriticalPoints

/-! # I.8.11. A global polynomial equation without extraneous real points -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.TorusHeight

open Real

def quartic (x : Space) :=
  (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + 3) ^ 2 - 16 * (x.1 ^ 2 + x.2.1 ^ 2)

theorem smooth_quartic : ContDiff ℝ ∞ quartic := by
  unfold quartic
  fun_prop

theorem meridian (x : Space) :
    quartic x = 0 ↔ (radial x - 2) ^ 2 + x.2.2 ^ 2 = 1 := by
  have h : radial x ^ 2 = x.1 ^ 2 + x.2.1 ^ 2 := sq_sqrt (by positivity)
  have hp : 0 < radial x ^ 2 + x.2.2 ^ 2 + 3 + 4 * radial x := by
    have : 0 ≤ radial x := sqrt_nonneg _
    positivity
  rw [show quartic x = ((radial x - 2)^2 + x.2.2^2 - 1) *
      (radial x ^ 2 + x.2.2 ^ 2 + 3 + 4 * radial x) by
    unfold quartic; rw [← h]; ring, mul_eq_zero, or_iff_left hp.ne', sub_eq_zero]

def unitPair (x y : ℝ) (h : x^2 + y^2 = 1) : Circle :=
  ⟨⟨x,y⟩,by
    change (⟨x,y⟩ : ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_def, Complex.normSq_mk,
      ← pow_two, ← pow_two, h, sqrt_one]⟩

theorem zero_level : quartic ⁻¹' {0} = torus := by
  ext x
  change quartic x = 0 ↔ _
  rw [meridian]
  constructor
  · intro h
    have hr : 0 < radial x := by nlinarith [sq_nonneg x.2.2]
    have hu : (x.1 / radial x)^2 + (x.2.1 / radial x)^2 = 1 := by
      rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hr.ne'), one_mul]
      exact (sq_sqrt (by positivity : 0 ≤ x.1^2 + x.2.1^2)).symm
    rw [← revolve_range]
    refine ⟨(unitPair _ _ hu,unitPair _ _ h),?_⟩
    change ((2 + (radial x - 2)) * (x.1 / radial x),
      (2 + (radial x - 2)) * (x.2.1 / radial x), x.2.2) = x
    rw [add_sub_cancel, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']
  · rintro ⟨p,rfl⟩
    rw [radial_surface]
    simp [surface,param]

end ANNS.TorusHeight
