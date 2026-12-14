module

public import ANNS.ChapterI.CircleHeight

/-! # I.8.9. Smooth coordinates for every middle sublevel -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.CircleHeight

open Real

def circle := {p : ℝ × ℝ | p.1^2 + p.2^2 = 1}
def sublevel (c : ℝ) := {p ∈ circle | p.2 < c}

def arc (t : ℝ) : ℝ × ℝ := (2*t*√(1-t^2),2*t^2-1)
def coord (x : ℝ × ℝ) := x.1 / √(2*(1-x.2))

theorem bounds {x : ℝ × ℝ} (hx : x ∈ circle) : -1 ≤ x.2 ∧ x.2 ≤ 1 := by
  change x.1^2+x.2^2=1 at hx
  constructor <;> nlinarith [sq_nonneg x.1]

theorem empty_sublevel {c : ℝ} (h : c ≤ -1) : sublevel c = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦ (h.trans (bounds hx.1).1).not_gt hx.2

theorem full_sublevel {c : ℝ} (h : 1 < c) : sublevel c = circle :=
  Subset.antisymm (fun _ hx ↦ hx.1) (fun _ hx ↦ ⟨hx,(bounds hx).2.trans_lt h⟩)

theorem continuous_arc : Continuous arc := by unfold arc; fun_prop

theorem smooth_arc {t : ℝ} (h : t^2 < 1) : ContDiffAt ℝ ∞ arc t := by
  have : 0 < 1-t^2 := sub_pos.mpr h
  unfold arc
  fun_prop (disch := positivity)

theorem smooth_coord {x : ℝ × ℝ} (h : x.2 < 1) : ContDiffAt ℝ ∞ coord x := by
  have : 0 < 1-x.2 := sub_pos.mpr h
  unfold coord
  fun_prop (disch := positivity)

theorem arc_mem {t : ℝ} (h : t^2 ≤ 1) : arc t ∈ circle := by
  change (2*t*√(1-t^2))^2 + (2*t^2-1)^2 = 1
  rw [mul_pow,sq_sqrt (sub_nonneg.mpr h)]
  ring

theorem coord_sq {x : ℝ × ℝ} (hx : x ∈ circle) (h : x.2 < 1) :
    coord x ^ 2 = (x.2+1)/2 := by
  have hp : 0 < 2*(1-x.2) := by linarith
  rw [coord,div_pow,sq_sqrt hp.le,div_eq_iff hp.ne']
  change x.1^2+x.2^2=1 at hx
  nlinarith

theorem arc_coord {x : ℝ × ℝ} (hx : x ∈ circle) (h : x.2 < 1) :
    arc (coord x) = x := by
  have hp : 0 < 1-(x.2+1)/2 := by linarith
  rw [arc,coord_sq hx h,coord,show 2*(1-x.2)= 2^2 * (1-(x.2+1)/2) by ring,
    sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  apply Prod.ext
  · simp only
    have he := (sqrt_pos_of_pos hp).ne'
    generalize √(1-(x.2+1)/2) = y at he ⊢
    field_simp
  · simp only; ring

theorem coord_arc {t : ℝ} (h : t^2 < 1) : coord (arc t) = t := by
  simp only [coord,arc]
  rw [show 2 * (1-(2*t^2-1)) = 2^2 * (1-t^2) by ring,
    sqrt_mul (by norm_num),sqrt_sq (by norm_num)]
  have he := (sqrt_pos_of_pos (sub_pos.mpr h)).ne'
  field_simp

end ANNS.CircleHeight
