module

public import ANNS.ChapterIII.DirichletPoincareShift
public import ANNS.ChapterIII.DirichletPoincareSegment

/-! # ANNS III.2.176. Integrated finite differences on a closed disk. -/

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


theorem outer {Z : Type} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {ν : Measure Z} [IsFiniteMeasureOnCompacts ν] [SFinite ν] {B : Set Z}
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] [SFinite μ] {S : Set Y}
    (hK : IsCompact B) (hS : IsCompact S) {f : Z → Y → ℝ}
    (hf : Continuous (uncurry f)) :
    IntegrableOn (fun x => ∫ y in S,f x y ∂μ) B ν := by
  have h : Integrable (uncurry f) ((ν.restrict B).prod (μ.restrict S)) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (hK.prod hS)
  exact h.integral_prod_left

theorem avg_bound {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {S : Set Y}
    (hs : μ S < ⊤) {h : Y → ℝ} (hh : IntegrableOn h S μ) (b : ℝ)
    (hg : ∀ y ∈ S,h y ≤ b) (hm : MeasurableSet S) :
    ∫ y in S,h y ∂μ ≤ μ.real S * b := by
  simpa only [setIntegral_const,smul_eq_mul] using setIntegral_mono_on hh
    (integrableOn_const (C:=b) hs.ne) hm hg

theorem integrated_shift (hu : ContDiff ℝ ∞ u) (hy : a ∈ closedBall (0:ℂ) (2*r)) (z : ℂ) :
    (∫ x in closedBall z r, (u (x+a) - u x)^2) ≤
      (2*r)^2 * (∫ y in closedBall z (3*r), energy u y) := by
  let B := closedBall z r
  let J := Icc (0:ℝ) 1
  let f (x : ℂ) (t : ℝ) := energy u (segment x a t)
  have hb := isCompact_closedBall z r
  have hj : IsCompact J := isCompact_Icc
  have hc : Continuous (uncurry f) :=
    (energy_cont hu).comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hh : Continuous (fun x => (u (x+a) - u x)^2) :=
    ((hu.continuous.comp (continuous_id.add continuous_const)).sub hu.continuous).pow 2
  have he (t : ℝ) (ht : t ∈ J) :
      ∫ x in B,f x t ≤ ∫ y in closedBall z (3*r), energy u y := by
    apply translate _ (energy_cont hu) (fun _ => sq_nonneg _) (isCompact_closedBall _ _)
    intro x hx
    have hm : t • a ∈ closedBall (0:ℂ) (2*r) := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1]
      rw [mem_closedBall,dist_zero_right] at hy
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy
    change x + t • a ∈ _
    rw [add_comm]
    exact shift_ball hx hm
  have hi := outer (μ:=volume) (ν:=volume) hb hj hc
  refine le_trans (setIntegral_mono_on (hh.continuousOn.integrableOn_compact hb)
    (hi.const_mul (‖a‖ ^ 2)) measurableSet_closedBall (fun x _ => along hu x a)) ?_
  rw [integral_const_mul,swap hb hj hc.continuousOn]
  apply mul_le_mul
  · rw [mem_closedBall,dist_zero_right] at hy
    exact pow_le_pow_left₀ (norm_nonneg _) hy _
  · have h := avg_bound (μ:=volume) hj.measure_lt_top
      (outer (μ:=volume) hj hb (show Continuous (uncurry (fun t x => f x t)) from hc.comp continuous_swap))
      _ he measurableSet_Icc
    simpa [J,Measure.real] using h
  · exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  exact sq_nonneg _

end Poincare

end Planar

end ANNS.ChapterIII.Uniformization
