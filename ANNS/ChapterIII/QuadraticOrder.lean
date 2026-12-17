module

public import ANNS.ChapterIII.NormalizeMetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! # ANNS III.1.9. A second order bound is equivalent to a constant first jet for C² functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {c : F}

def QuadraticOrder (f : E → F) (c : F) : Prop :=
  (fun z ↦ f z - c) =O[𝓝 0] fun z ↦ ‖z‖ ^ 2

theorem QuadraticOrder.jet (h : QuadraticOrder f c) :
    f 0 = c ∧ HasFDerivAt f (0 : E →L[ℝ] F) 0 := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp h
  have he : f 0 = c := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hC.self_of_nhds))
  refine ⟨he,hasFDerivAt_iff_isLittleO.mpr ?_⟩
  have ho := (show (fun z ↦ f z - c) =O[𝓝 0] fun z ↦ ‖z‖ ^ 2 from h)
  have ht := isLittleO_pow_sub_pow_sub (0 : E) (by decide : 1 < 2)
  simp only [sub_zero,pow_one] at ht
  simpa only [he,zero_apply,sub_zero] using
    (ho.trans_isLittleO ht).of_norm_right (g' := fun z : E ↦ z)

theorem quadratic_of_jet (hf : ContDiffAt ℝ 2 f 0) (he : f 0 = c)
    (hd : HasFDerivAt f (0 : E →L[ℝ] F) 0) : QuadraticOrder f c := by
  have h1 := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp h1.isBigO_sub
  simp only [hd.fderiv,sub_zero] at hb
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hb.and (hf.eventually (by norm_num)))
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [ball_mem_nhds (0:E) hr] with y hy
  have inc : closedBall (0:E) ‖y‖ ⊆ ball (0:E) r :=
    closedBall_subset_ball (by simpa using hy)
  have hf' : ∀ w ∈ closedBall (0:E) ‖y‖, DifferentiableAt ℝ f w :=
    fun _ hw ↦ (hs (inc hw)).2.differentiableAt (by norm_num)
  have hbound : ∀ w ∈ closedBall (0:E) ‖y‖, ‖fderiv ℝ f w‖ ≤ C * ‖y‖ :=
    fun _ hw ↦ (hs (inc hw)).1.trans (mul_le_mul_of_nonneg_left
      (by simpa using hw) hC.le)
  have h := (convex_closedBall (0:E) ‖y‖).norm_image_sub_le_of_norm_fderiv_le
    hf' hbound (mem_closedBall_self (norm_nonneg _)) (show y ∈ closedBall (0:E) ‖y‖ by simp)
  simpa [he,pow_two,mul_assoc] using h

theorem quadratic_iff_jet (hf : ContDiffAt ℝ 2 f 0) :
    QuadraticOrder f c ↔ f 0 = c ∧ HasFDerivAt f (0 : E →L[ℝ] F) 0 :=
  ⟨QuadraticOrder.jet,fun h ↦ quadratic_of_jet hf h.1 h.2⟩

end ANNS.ChapterIII.NormalCoordinates
