module

public import ANNS.ChapterIII.DirichletPoincareDouble

/-! # ANNS III.2.176. A Poincaré inequality with the gradient measured on the triple disk. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open MeasureTheory Complex
open scoped ContDiff ENNReal

namespace Planar

variable {u v : ℂ → ℝ} {h : ℝ → ℝ}

namespace Poincare


def mean (z : ℂ) (r : ℝ) (u : ℂ → ℝ) :=
  (∫ y in closedBall z r,u y) / volume.real (closedBall z r)

theorem volume_pos (z : ℂ) (hr : 0 < r) : 0 < volume.real (closedBall z r) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume z hr).ne' measure_closedBall_lt_top.ne

theorem at_center (hu : Continuous u) (hr : 0 < r) {x : ℂ} (hx : x ∈ closedBall z r) :
    volume.real (closedBall z r) * (u x - mean z r u)^2 ≤
      ∫ a in closedBall (0:ℂ) (2*r), (u (x+a) - u x)^2 := by
  let B := closedBall z r
  have hB := isCompact_closedBall z r
  have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hB.measure_lt_top⟩
  have hp : 0 < (volume.restrict B).real univ := by
    rw [measureReal_restrict_apply_univ]; exact volume_pos z hr
  have hh := center_le hp (hu.continuousOn.integrableOn_compact hB)
    ((hu.pow 2).continuousOn.integrableOn_compact hB) (u x)
  rw [measureReal_restrict_apply_univ] at hh
  refine hh.trans ?_
  have hd : MapsTo (fun y => y + -x) B (closedBall (0:ℂ) (2*r)) := by
    intro y hy
    change y + -x ∈ _
    rw [mem_closedBall,dist_zero_right,← sub_eq_add_neg,← dist_eq_norm]
    have ha := mem_closedBall.mp hx
    have hb := mem_closedBall.mp hy
    linarith [dist_triangle y z x,dist_comm z x]
  have he := translate hd (k:=fun v => (u (x+v)-u x)^2)
    (((hu.comp (continuous_const.add continuous_id)).sub continuous_const).pow 2)
    (fun _ => sq_nonneg _) (isCompact_closedBall _ _)
  have hs (y : ℂ) : x + (y + -x) = y := by abel
  simpa only [hs] using he

def constant (z : ℂ) (r : ℝ) :=
  volume.real (closedBall (0:ℂ) (2*r)) * (2*r)^2 / volume.real (closedBall z r)

theorem nonneg (z : ℂ) (r : ℝ) : 0 ≤ constant z r := by
  unfold constant
  positivity

theorem disk (hu : ContDiff ℝ ∞ u) (z : ℂ) (hr : 0 < r) :
    (∫ x in closedBall z r,(u x - mean z r u)^2) ≤
    constant z r * ∫ y in closedBall z (3*r), energy u y := by
  let B := closedBall z r
  let A := closedBall (0:ℂ) (2*r)
  let k (x a : ℂ) := (u (x+a) - u x)^2
  have hc : Continuous (uncurry k) :=
    ((hu.continuous.comp (continuous_fst.add continuous_snd)).sub
      (hu.continuous.comp continuous_fst)).pow 2
  have hb := isCompact_closedBall z r
  have ha := isCompact_closedBall (0:ℂ) (2*r)
  have he := avg_bound (μ:=volume) ha.measure_lt_top
    (outer (ν:=volume) ha hb (f:=fun a x => k x a) (hc.comp continuous_swap))
    _ (fun a h => integrated_shift hu h z) measurableSet_closedBall
  rw [constant,div_mul_eq_mul_div,le_div_iff₀ (volume_pos _ hr),mul_comm _ (volume.real _),
    ← integral_const_mul]
  refine le_trans (setIntegral_mono_on (continuous_const.mul
    ((hu.continuous.sub continuous_const).pow 2) |>.continuousOn.integrableOn_compact hb)
    (outer (μ:=volume) (ν:=volume) hb ha hc) measurableSet_closedBall
    (fun _ hx => at_center hu.continuous hr hx)) ?_
  rw [swap hb ha hc.continuousOn,mul_assoc]
  exact he

end Poincare

end Planar

end ANNS.ChapterIII.Uniformization
