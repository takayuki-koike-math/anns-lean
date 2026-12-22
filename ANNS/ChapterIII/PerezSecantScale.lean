module

public import ANNS.ChapterIII.PerezRegularPart

/-! # ANNS v1.2, III.3.27. A continuous rescaling of the exterior chart including the endpoint at infinity -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open ExteriorHolomorphic

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}

/-- Put the infinite end of the dilation at zero, using the existing
regular part of the Laurent expansion (263). -/
def scaleAt (h : OpenPartialHomeomorph ℂ ℂ) (u : ℝ) (z : ℂ) : ℂ :=
  z * regularPart h ((u : ℂ) / z)

theorem scaleAt_zero (h : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) :
    scaleAt h 0 z = z * regularPart h 0 := by simp [scaleAt]

theorem reciprocal_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {z : ℂ} (hz : 1 < ‖z‖) : (u:ℂ) / z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
  exact (div_lt_one (zero_lt_one.trans hz)).mpr (hu.2.trans_lt hz)

theorem exterior_ratio (hh : Exterior K h) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ne : u ≠ 0)
    {z : ℂ} (hz : 1 < ‖z‖) : z / (u:ℂ) ∈ h.source := by
  apply hh.source_iff.mpr
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
  exact (one_lt_div (lt_of_le_of_ne hu.1 (Ne.symm ne))).mpr (hu.2.trans_lt hz)

theorem scaleAt_eq (h : OpenPartialHomeomorph ℂ ℂ) {u : ℝ} (hu : u ≠ 0)
    {z : ℂ} (hz : 1 < ‖z‖) :
    scaleAt h u z = (u:ℂ) * h (z / (u:ℂ)) := by
  have nz := norm_pos_iff.mp (zero_lt_one.trans hz)
  rw [scaleAt,regularPart_eval h (div_ne_zero (Complex.ofReal_ne_zero.mpr hu) nz),inv_div,
    ← mul_assoc,mul_div_cancel₀ _ nz]

theorem scaleAt_one (h : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    scaleAt h 1 z = h z := by
  rw [scaleAt_eq h one_ne_zero hz,Complex.ofReal_one,div_one,one_mul]

end ANNS.ChapterIII.Dynamics.Perez.Periodic
