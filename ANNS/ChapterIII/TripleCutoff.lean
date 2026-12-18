module

public import ANNS.ChapterIII.TriplePolynomial
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # ANNS III.2.92. A smooth angular cutoff equal to one near the diagonal and zero near the axes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.TriplePoint

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical


open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Strict

variable {z x y v : H 2} {t r δ : ℝ}

def angle (z : H 2) : ℝ := ‖z 0 - z 1‖^2 / square z

def cutoff (z : H 2) : ℝ := smoothTransition (2 - 4 * angle z)

def traceFn (z : H 2) : ℝ := cutoff z * (z 0).re

theorem angle_smooth (hx : x ≠ 0) : ContDiffAt ℝ 2 angle x := by
  have h (i) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℂ) i (n := 2)
  exact (((h 0).sub (h 1)).norm_sq ℂ).contDiffAt.div square_c2.contDiffAt
    (FubiniStudy.sq_pos hx).ne'

theorem trace_smooth (hx : x ≠ 0) : ContDiffAt ℝ 2 traceFn x := by
  have ha : ContDiffAt ℝ 2 cutoff x := smoothTransition.contDiffAt.comp x
    (contDiffAt_const.sub (contDiffAt_const.mul (angle_smooth hx)))
  exact ha.mul (Complex.reCLM.contDiff.contDiffAt.comp x
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℂ) 0).contDiffAt)

theorem diag (hx : x 0 = x 1) : traceFn x = (x 0).re := by
  simp [traceFn,cutoff,angle,hx,smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2)]

theorem axis_angle (hx : x ≠ 0) (h : x 0 = 0 ∨ x 1 = 0) : angle x = 1 := by
  have hp := FubiniStudy.sq_pos hx
  unfold angle square
  have he : ‖x 0 - x 1‖ ^ 2 = FubiniStudy.sq x := by
    rcases h with h|h <;> simp [FubiniStudy.sq,Fin.sum_univ_two,h]
  rw [he,div_self hp.ne']

theorem axis (h : x 0 = 0 ∨ x 1 = 0) : traceFn x = 0 := by
  by_cases hx : x = 0
  · simp [hx,traceFn]
  norm_num [traceFn,cutoff,axis_angle hx h]

theorem plateau (hx : x ≠ 0) (h : poly x = 0) :
    ∃ c : ℝ, ∀ᶠ z in 𝓝 x, traceFn z = c * (z 0).re := by
  have hc := (angle_smooth hx).continuousAt
  by_cases p : x 0 = x 1
  · refine ⟨1,?_⟩
    filter_upwards [hc.eventually (gt_mem_nhds
      (show angle x < 1/4 by simp [angle,p]))] with z hz
    exact congrArg (· * (z 0).re) (smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-4*angle z))
  have ha : x 0 = 0 ∨ x 1 = 0 := by simpa [zero_iff,p] using h
  refine ⟨0,?_⟩
  filter_upwards [hc.eventually (lt_mem_nhds
    (show 1/2 < angle x by rw [axis_angle hx ha]; norm_num))] with z hz
  exact congrArg (· * (z 0).re) (smoothTransition.zero_of_nonpos (by linarith : 2-4*angle z ≤ 0))

end ANNS.ChapterIII.Plurisubharmonic.TriplePoint
