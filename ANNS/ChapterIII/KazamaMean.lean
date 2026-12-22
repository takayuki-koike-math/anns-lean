module

public import ANNS.ChapterIII.KazamaConstantTerm

/-! # ANNS III.2.198. The Laurent average is continuous and annihilates rotation coboundaries -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence

abbrev unitCircle := sphere (0:ℂ) 1

def inclusion : C(↥unitCircle,↥starPlane) :=
  ⟨fun z => ⟨z.val,norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.property];exact one_ne_zero)⟩,
    continuous_subtypeVal.subtype_mk _⟩

def trace : Space starPlane →L[ℂ] C(↥unitCircle,ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ inclusion).comp (values starPlane)

theorem estimate (f : Space starPlane) :
    ‖meanLin f‖ ≤ ‖scale⁻¹‖ * (2 * Real.pi * 1 * ‖trace f‖) := by
  change ‖positive (raw f) 0‖ ≤ _
  rw [(punctured f).positive_eq (R:=1) (by simp),norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold contour
  apply circleIntegral.norm_integral_le_of_norm_le_const (by norm_num)
  intro z hz
  have h : z ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz];exact one_ne_zero)
  rw [sub_zero,norm_smul,norm_inv,mem_sphere_zero_iff_norm.mp hz,inv_one,one_mul,raw,
    extend_eq _ (show z ∈ starPlane from h)]
  exact (trace f).norm_coe_le_norm ⟨z,hz⟩

theorem mean_continuous : Continuous meanLin := by
  apply continuous_iff_continuousAt.mpr
  intro f
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g:=fun x => ‖scale⁻¹‖ * (2 * Real.pi * 1 * ‖trace (x-f)‖)) (fun _ => norm_nonneg _) (fun g => ?_) ?_
  · rw [← map_sub]
    exact estimate (g-f)
  · have h := ((trace.continuous.sub (continuous_const (y:=trace f))).norm).continuousAt (x:=f)
    have k := (h.const_mul (2 * Real.pi * 1)).const_mul ‖scale⁻¹‖
    simpa only [ContinuousAt,Pi.sub_apply,sub_self,norm_zero,mul_zero,map_sub] using k

def mean : Space starPlane →L[ℂ] ℂ := ⟨meanLin,mean_continuous⟩

theorem mean_constant (c : ℂ) : mean (constants c) = c := by
  exact normalized (constants c) (g:=fun _ => c) (h:=fun _ => 0)
    (fun _ => analyticAt_const) (fun _ => analyticAt_const) rfl
    (fun _ h => by rw [raw_const _ h,add_zero])

theorem mean_diff (p : stable u starPlane) (f : Space starPlane) :
    mean (operator p f) = 0 := by
  obtain ⟨g,h,a,b,_,_,d⟩ := parts f
  have t : u ≠ 0 := by
    have e := p 1 one_ne_zero
    rw [mul_one] at e
    exact e
  refine (normalized (operator p f) (g:=fun y => g (u*y) - g y)
    (h:=fun y => h (u⁻¹*y) - h y)
    (fun y => ((a _).comp (analyticAt_const.mul analyticAt_id)).sub (a y))
    (fun y => ((b _).comp (analyticAt_const.mul analyticAt_id)).sub (b y))
    (by simp) ?_).trans (by simp)
  intro z hz
  rw [raw_shift p f hz,d _ (mul_ne_zero t hz),d _ hz,mul_inv]
  ring

end ANNS.ChapterIII.Kazama

