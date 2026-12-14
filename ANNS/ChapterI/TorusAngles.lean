module

public import ANNS.ChapterI.TorusSurface

/-! # I.8.11. Smooth inverse angles on neighborhoods of the embedded torus -/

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

def east (p : ℝ × ℝ) (x : Space) : ℝ :=
  (x.2.1 * cos p.1 - x.1 * sin p.1) / radial x

def north (p : ℝ × ℝ) (x : Space) : ℝ :=
  x.2.2 * cos p.2 - (radial x - 2) * sin p.2

theorem east_surface (p q : ℝ × ℝ) : east p (surface q) = sin (q.1 - p.1) := by
  rw [east, radial_surface, div_eq_iff (radius_pos q.2).ne', sin_sub]
  simp only [surface, param]
  ring

theorem north_surface (p q : ℝ × ℝ) : north p (surface q) = sin (q.2 - p.2) := by
  rw [north, radial_surface, sin_sub]
  simp [surface, param]

def angles (p : ℝ × ℝ) (x : Space) : ℝ × ℝ :=
  (p.1 + arcsin (east p x), p.2 + arcsin (north p x))

theorem smooth_radial (p : ℝ × ℝ) : ContDiffAt ℝ ∞ radial (surface p) := by
  apply ContDiffAt.sqrt
  · fun_prop
  · rw [radius_sq]
    exact pow_ne_zero _ (radius_pos p.2).ne'

theorem smooth_angles (p : ℝ × ℝ) : ContDiffAt ℝ ∞ (angles p) (surface p) := by
  have he : ContDiffAt ℝ ∞ (east p) (surface p) := by
    refine ContDiffAt.div (f := fun x : Space ↦ x.2.1 * cos p.1 - x.1 * sin p.1)
      (by fun_prop) (smooth_radial p) ?_
    rw [radial_surface]
    exact (radius_pos _).ne'
  have hn : ContDiffAt ℝ ∞ (north p) (surface p) := by
    unfold north
    have := smooth_radial p
    fun_prop
  exact (contDiffAt_const.add ((Real.contDiffAt_arcsin (by simp [east_surface])
    (by simp [east_surface])).comp _ he)).prodMk
      (contDiffAt_const.add ((Real.contDiffAt_arcsin (by simp [north_surface])
        (by simp [north_surface])).comp _ hn))

theorem angles_left (p : ℝ × ℝ) :
    ∀ᶠ q in 𝓝 p, angles p (surface q) = q := by
  have h : Ioo (-(π/2)) (π/2) ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith [pi_pos]) (by positivity)
  have h₁ : Tendsto (fun q : ℝ × ℝ ↦ q.1 - p.1) (𝓝 p) (𝓝 0) := by
    simpa using (continuous_fst.continuousAt (x := p)).tendsto.sub_const p.1
  have h₂ : Tendsto (fun q : ℝ × ℝ ↦ q.2 - p.2) (𝓝 p) (𝓝 0) := by
    simpa using (continuous_snd.continuousAt (x := p)).tendsto.sub_const p.2
  filter_upwards [h₁ h,h₂ h] with q hq hq'
  unfold angles
  rw [east_surface, north_surface, arcsin_sin hq.1.le hq.2.le, arcsin_sin hq'.1.le hq'.2.le]
  simp

theorem angles_right (p : ℝ × ℝ) :
    ∀ᶠ x in 𝓝[torus] (surface p), surface (angles p x) = x := by
  rw [← surface_nhds, eventually_map]
  exact (angles_left p).mono fun _ h ↦ congrArg surface h

end ANNS.TorusHeight
