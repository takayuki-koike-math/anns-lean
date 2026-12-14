module

public import ANNS.ChapterI.TorusHalfAngle

/-! # I.8.11. Explicit disk charts at the two extrema -/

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

def toCap (x : Space) := (along x, across x)
def fromCap (p : ℝ × ℝ) : Space :=
  rebuild (3-p.2^2) p.1 (p.2*√(2-p.2^2))

def cap := {x ∈ torus | x.1 < -1}
def planar (a : ℝ) := {p : ℝ × ℝ | p.1^2 + p.2^2 ≤ a}

theorem cap_bounds {x : Space} (h : x ∈ cap) : 1 < radial x ∧ x.1 < radial x := by
  obtain ⟨hx,hf⟩ := h
  have hr := (radius_bounds hx).1
  exact ⟨by nlinarith [radial_sq x,sq_nonneg x.2.1],by linarith⟩

theorem cap_norm {x : Space} (h : x ∈ cap) :
    (toCap x).1^2 + (toCap x).2^2 = x.1 + 3 := by
  obtain ⟨hr,hx⟩ := cap_bounds h
  rw [toCap]
  simp only [along_sq hx,across_sq h.1 hr]
  ring

theorem cap_left {x : Space} (h : x ∈ cap) : fromCap (toCap x) = x := by
  obtain ⟨hr,hx⟩ := cap_bounds h
  simp only [toCap,fromCap,across_sq h.1 hr,sub_sub_cancel]
  rw [show 2-(3-radial x) = radial x-1 by ring,across,
    div_mul_cancel₀ _ (sqrt_pos_of_pos (sub_pos.mpr hr)).ne',rebuild_along hx]

theorem cap_recover (p : ℝ × ℝ) (hp : p.1^2 + p.2^2 < 2) :
    fromCap p ∈ torus ∧ toCap (fromCap p) = p := by
  have he : 0 < 2-p.2^2 := by nlinarith [sq_nonneg p.1]
  have hr : 0 ≤ 3-p.2^2 := by linarith
  have hy : p.1^2 < 2*(3-p.2^2) := by linarith
  constructor
  · rw [meridian_iff,fromCap,radial_rebuild hr hy.le]
    change (3-p.2^2-2)^2 + (p.2*√(2-p.2^2))^2 = 1
    rw [mul_pow,sq_sqrt he.le]
    ring
  · rw [toCap,fromCap,along_rebuild hr hy,across,radial_rebuild hr hy.le]
    change (p.1,p.2*√(2-p.2^2)/√(3-p.2^2-1)) = p
    rw [show 3-p.2^2-1 = 2-p.2^2 by ring,mul_div_cancel_right₀ _ (sqrt_pos_of_pos he).ne']

theorem cap_height (p : ℝ × ℝ) : (fromCap p).1 = p.1^2 + p.2^2 - 3 := by
  simp only [fromCap,rebuild]
  ring

theorem smooth_toCap {x : Space} (h : x ∈ cap) : ContDiffAt ℝ ∞ toCap x := by
  obtain ⟨hr,hx⟩ := cap_bounds h
  have hd : ContDiffAt ℝ ∞ radial x := by
    obtain ⟨p,hp⟩ := h.1
    rw [← hp]
    exact smooth_radial p
  unfold toCap along across
  have hy : 0 < radial x - x.1 := sub_pos.mpr hx
  have hz : 0 < radial x - 1 := sub_pos.mpr hr
  fun_prop (disch := first | assumption | positivity)

theorem smooth_fromCap {p : ℝ × ℝ} (h : p.1^2 + p.2^2 < 2) :
    ContDiffAt ℝ ∞ fromCap p := by
  have he : 0 < 2-p.2^2 := by nlinarith [sq_nonneg p.1]
  have hy : 0 < 2*(3-p.2^2)-p.1^2 := by linarith
  unfold fromCap rebuild
  fun_prop (disch := positivity)

end ANNS.TorusHeight
