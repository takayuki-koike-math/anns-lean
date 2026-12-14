module

public import ANNS.ChapterI.ShellRepresentative
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Increasing annular means for subharmonic functions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

open TopologicalSpace
variable {Ω : Opens ℂ}

def zoom (a : ℝ) (z x : ℂ) := z + √a • x

theorem zoom_radius (ha : 0 ≤ a) : √a * √(2 * 1) = √(2 * a) := by
  rw [mul_one,← Real.sqrt_mul ha,mul_comm a]

theorem zoom_mem (ha : 0 ≤ a) {x : ℂ} (hx : x ∈ disk 1 0) (z : ℂ) :
    zoom a z x ∈ disk a z := by
  rw [mem_closedBall_iff_norm,zoom,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
    (sqrt_nonneg _),← zoom_radius ha]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (sqrt_nonneg _)

theorem shell_zoom (ha : 0 < a) (z x : ℂ) :
    shell a z (zoom a z x) = a⁻¹ * shell 1 0 x := by
  simp only [shell,k,Function.comp_apply,zoom,sqr,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,Real.sq_sqrt ha.le,sub_zero,inv_one,one_mul,
    mul_div_cancel_left₀ _ ha.ne',div_eq_inv_mul]

theorem mean_zoom (ha : 0 < a) (z : ℂ) (f : ℂ → ℝ) :
    mean a f z = mean 1 (f ∘ zoom a z) 0 := by
  unfold mean
  have e := Measure.integral_comp_smul_of_nonneg (E := ℂ) volume
    (fun x ↦ shell a z (z+x) * f (z+x)) (√a) (hR := sqrt_nonneg _)
  rw [show Module.finrank ℝ ℂ = 2 by simp,Real.sq_sqrt ha.le,smul_eq_mul,
    integral_add_left_eq_self (fun y ↦ shell a z y * f y) z] at e
  have H : (fun x ↦ shell a z (z + √a • x) * f (z + √a • x)) =
      fun x ↦ a⁻¹ * (shell 1 0 x * (f ∘ zoom a z) x) :=
    funext fun x ↦ by
      change shell a z (zoom a z x) * f (zoom a z x) = _
      rw [shell_zoom ha,mul_assoc];rfl
  rw [H,integral_const_mul] at e
  exact congrArg (π⁻¹ * ·) ((mul_right_inj' (inv_ne_zero ha.ne')).mp e).symm

theorem zoom_circle (a r : ℝ) (z : ℂ) (θ : ℝ) :
    zoom a z (circleMap 0 r θ) = circleMap z (√a*r) θ := by
  simp [zoom,circleMap,Complex.real_smul,mul_assoc]

theorem zoom_average (a r : ℝ) (z : ℂ) (f : ℂ → ℝ) :
    circleAverage (f ∘ zoom a z) 0 r = circleAverage f z (√a*r) := by
  simp only [circleAverage_def,Function.comp_apply,zoom_circle]

theorem zoom_clip_upper (hu : UpperSemicontinuousOn u U) (ha : 0 < a) (hs : disk a z ⊆ U) :
    UpperSemicontinuousOn (u ∘ zoom a z) (disk 1 0) :=
  hu.comp (show Continuous (zoom a z) by unfold zoom;fun_prop).continuousOn
    (fun _ hx ↦ hs (zoom_mem ha.le hx z))

theorem clipped_mono (hu : SubharmonicOn u U) (ha : 0 < a) (h : a ≤ d) (hs : disk d z ⊆ U)
    (b : ℝ) : mean a (clip b u) z ≤ mean d (clip b u) z := by
  have hd := ha.trans_le h
  have A := zoom_clip_upper hu.upper ha ((disk_mono h).trans hs)
  have B := zoom_clip_upper hu.upper hd hs
  rw [mean_zoom ha,mean_zoom hd]
  apply shell_compare zero_lt_one (shell_clip_int A zero_lt_one b) (shell_clip_int B zero_lt_one b)
  intro r hr _ he
  have t : sphere (0 : ℂ) r ⊆ disk 1 0 :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall he)
  refine ⟨clip_integrable A hr.le t b,clip_integrable B hr.le t b,?_⟩
  change circleAverage (clip b u ∘ zoom a z) 0 r ≤ circleAverage (clip b u ∘ zoom d z) 0 r
  rw [zoom_average,zoom_average]
  apply circle_mono hu _ b (by positivity) (mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) hr.le)
  apply Subset.trans _ hs
  exact closedBall_subset_closedBall ((mul_le_mul_of_nonneg_left he (sqrt_nonneg d)).trans_eq
    (zoom_radius hd.le))

end Radial

end ANNS.OneVariable
