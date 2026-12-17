module

public import ANNS.ChapterIII.ImplicitJet
public import Mathlib.Analysis.Calculus.MeanValue

/-! # ANNS III.1.14. Peano and cubic remainders when the second jet vanishes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII.Jet

open Set Filter Asymptotics Metric
open scoped Topology ContDiff Classical

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {x : E}

theorem little_gain {d : ℕ} (hf : ContDiffAt ℝ 1 f 0) (h0 : f 0 = 0)
    (hd : fderiv ℝ f =o[𝓝 0] fun u : E ↦ ‖u‖ ^ d) :
    f =o[𝓝 0] fun u : E ↦ ‖u‖ ^ (d+1) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by simp))
  have hx := mem_ball_self (x := (0:E)) hr
  have hh := (convex_ball (0:E) r).isLittleO_pow_succ (f := f) (f' := fderiv ℝ f) (n := d)
    hx (fun _ hy ↦ ((show ContDiffAt ℝ 1 f _ from hb hy).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (by simpa only [sub_zero,nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ hr)] using hd)
  simpa only [sub_zero,nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ hr),h0] using hh

theorem big_gain {d : ℕ} (hf : ContDiffAt ℝ 1 f 0) (h0 : f 0 = 0)
    (hd : fderiv ℝ f =O[𝓝 0] fun u : E ↦ ‖u‖ ^ d) :
    f =O[𝓝 0] fun u : E ↦ ‖u‖ ^ (d+1) := by
  obtain ⟨c,hc,h⟩ := isBigO_iff'.mp hd
  simp only [norm_pow,norm_norm] at h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (h.and (hf.eventually (by simp)))
  refine isBigO_iff.mpr ⟨c,?_⟩
  filter_upwards [ball_mem_nhds (0:E) hr] with u hu
  have hs := (convex_ball (0:E) r).segment_subset (mem_ball_self hr) hu
  have hl : ∀ y ∈ segment ℝ 0 u, ‖fderiv ℝ f y‖ ≤ c * ‖u‖ ^ d := by
    intro y hy
    have h₁ : ‖y‖ ≤ ‖u‖ := by simpa using norm_sub_le_of_mem_segment hy
    exact (hb (hs hy)).1.trans (by gcongr)
  have he := (convex_segment (0:E) u).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := f) (f' := fderiv ℝ f)
    (fun _ hy ↦ ((show ContDiffAt ℝ 1 f _ from (hb (hs hy)).2).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    hl (left_mem_segment ℝ (0:E) u) (right_mem_segment ℝ (0:E) u)
  simpa only [norm_pow,norm_mul,norm_norm,h0,sub_zero,pow_succ,← mul_assoc] using he

theorem quadratic_remainder (hf : ContDiffAt ℝ 2 f 0) (h₀ : f 0 = 0)
    (h₁ : fderiv ℝ f 0 = 0) (h₂ : ∀ u, sndD f 0 u u = 0) :
    f =o[𝓝 0] fun u : E ↦ ‖u‖ ^ 2 := by
  have hh := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd := hh.hasFDerivAt.isLittleO.norm_right
  apply little_gain (d := 1) (hf.of_le (by norm_num)) h₀
  simpa [h₁,sndD_zero_of_diag hf h₂] using hd

theorem cubic_remainder (hf : ContDiffAt ℝ 3 f 0) (h₀ : f 0 = 0)
    (h₁ : fderiv ℝ f 0 = 0) (h₂ : ∀ u, sndD f 0 u u = 0) :
    f =O[𝓝 0] fun u : E ↦ ‖u‖ ^ 3 := by
  have h := hf.fderiv_right (m := 2) (by norm_num)
  have hh := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  apply big_gain (d := 2) (hf.of_le (by norm_num)) h₀
  apply big_gain (d := 1) (h.of_le (by norm_num)) h₁
  simpa [sndD_zero_of_diag (hf.of_le (by norm_num)) h₂] using hh.isBigO_sub.norm_right

end ANNS.ChapterIII.Jet
