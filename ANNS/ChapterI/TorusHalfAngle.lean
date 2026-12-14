module

public import ANNS.ChapterI.TorusRegular

/-! # I.8.11. Half-angle coordinates at the regular levels -/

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

def closedLevel (c : ℝ) := {x ∈ torus | x.1 ≤ c}
def openLevel (c : ℝ) := {x ∈ torus | x.1 < c}

theorem meridian_iff (x : Space) : x ∈ torus ↔ (radial x - 2) ^ 2 + x.2.2 ^ 2 = 1 := by
  rw [← zero_level]
  exact meridian x

theorem radial_sq (x : Space) : radial x ^ 2 = x.1 ^ 2 + x.2.1 ^ 2 :=
  sq_sqrt (by positivity)

theorem radius_bounds {x : Space} (hx : x ∈ torus) : 1 ≤ radial x ∧ radial x ≤ 3 := by
  have h := (meridian_iff x).mp hx
  constructor <;> nlinarith [sq_nonneg x.2.2]

theorem height_bounds {x : Space} (hx : x ∈ torus) : -3 ≤ x.1 ∧ x.1 ≤ 3 := by
  have h := radius_bounds hx
  constructor <;> nlinarith [radial_sq x, sq_nonneg x.2.1]

theorem empty_level {c : ℝ} (h : c < -3) : closedLevel c = ∅ := by
  exact eq_empty_of_forall_notMem fun _ hx ↦
    (h.trans_le (height_bounds hx.1).1).not_ge hx.2

theorem full_level {c : ℝ} (h : 3 < c) : closedLevel c = torus := by
  exact Subset.antisymm (fun _ hx ↦ hx.1) (fun _ hx ↦ ⟨hx,(height_bounds hx).2.trans h.le⟩)

def along (x : Space) : ℝ := x.2.1 / √(radial x - x.1)
def across (x : Space) : ℝ := x.2.2 / √(radial x - 1)

theorem along_sq {x : Space} (h : x.1 < radial x) :
    along x ^ 2 = radial x + x.1 := by
  rw [along,div_pow,sq_sqrt (sub_nonneg.mpr h.le),div_eq_iff (sub_pos.mpr h).ne']
  nlinarith [radial_sq x]

theorem across_sq {x : Space} (hx : x ∈ torus) (h : 1 < radial x) :
    across x ^ 2 = 3 - radial x := by
  rw [across,div_pow,sq_sqrt (sub_nonneg.mpr h.le),div_eq_iff (sub_pos.mpr h).ne']
  nlinarith [(meridian_iff x).mp hx]

def rebuild (r y z : ℝ) : Space := (y^2-r, y*√(2*r-y^2),z)

theorem radial_rebuild {r y : ℝ} (hr : 0 ≤ r) (hy : y^2 ≤ 2*r) (z : ℝ) :
    radial (rebuild r y z) = r := by
  simp only [radial,rebuild,mul_pow,sq_sqrt (sub_nonneg.mpr hy)]
  rw [show (y^2-r)^2 + y^2 * (2*r-y^2) = r^2 by ring,sqrt_sq hr]

theorem along_rebuild {r y : ℝ} (hr : 0 ≤ r) (hy : y^2 < 2*r) (z : ℝ) :
    along (rebuild r y z) = y := by
  rw [along,radial_rebuild hr hy.le]
  change y * √(2*r-y^2) / √(r - (y^2-r)) = y
  rw [show r - (y^2-r) = 2*r-y^2 by ring, mul_div_cancel_right₀ _
    (sqrt_pos_of_pos (sub_pos.mpr hy)).ne']

theorem rebuild_along {x : Space} (h : x.1 < radial x) :
    rebuild (radial x) (along x) x.2.2 = x := by
  unfold rebuild
  rw [along_sq h,add_sub_cancel_left,show 2*radial x - (radial x+x.1) = radial x-x.1 by ring,
    along,div_mul_cancel₀ _ (sqrt_pos_of_pos (sub_pos.mpr h)).ne']

theorem continuous_radial : Continuous radial := by unfold radial; fun_prop

theorem continuous_along {x : Space} (h : x.1 < radial x) : ContinuousAt along x := by
  unfold along
  exact (continuous_snd.fst.continuousAt).div
    ((continuous_radial.sub continuous_fst).sqrt.continuousAt)
    (sqrt_pos_of_pos (sub_pos.mpr h)).ne'

end ANNS.TorusHeight
