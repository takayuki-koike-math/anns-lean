module

public import Oka.CutOperator

/-! Commuting the Cauchy projection past multiplication. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex MeasureTheory
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (P : PathData V) {p : V} {m f g : V → ℂ} {k l : V × ℂ → ℂ}

namespace PathData



omit [FiniteDimensional ℂ V] in
theorem slope_prod {e : V} (hm : AnalyticAt ℂ m p) (hf : AnalyticAt ℂ f p) (s : ℂ) :
    slopeAt e (m * f) p s =
      slopeAt e m p s * f (p + s • e) + m p * slopeAt e f p s := by
  by_cases h : s = 0
  · subst s
    let u := fun t : ℂ => p + t • e
    have hu : AnalyticAt ℂ u 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have h0 : u 0 = p := by simp [u]
    simp only [slopeAt,dslope_same,zero_smul,add_zero]
    exact (deriv_mul (hm.comp_of_eq hu h0).differentiableAt
      (hf.comp_of_eq hu h0).differentiableAt).trans (by simp only [Function.comp_apply,h0]; rfl)
  simp only [slope_value s h,Pi.mul_apply]
  ring

theorem slope_integrable (hf : AnalyticAt ℂ f p) (h : P.along f p) :
    IntervalIntegrable (fun t : ℝ => slopeAt P.e f p ((t:ℂ)-P.z p)) volume P.a P.b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le P.le]
  intro t ht
  exact (ContinuousAt.comp (f := fun t : ℝ => (p,(t:ℂ)-P.z p))
    (slope_hol hf ((t:ℂ)-P.z p) (h t ht)).continuousAt
    (continuous_const.prodMk (continuous_ofReal.sub continuous_const)).continuousAt).continuousWithinAt

theorem comm (hm : AnalyticAt ℂ m p) (hf : AnalyticAt ℂ f p)
    (h : P.along m p) (g : P.along f p) :
    P.up (m * f) p - m p * P.dn f p = m p * f p + P.integrate (P.kernel m) f p := by
  have hh : P.along (m * f) p := fun t ht => (h t ht).mul (g t ht)
  have he : subtracted P.e P.z (m * f) P.a P.b p - m p * subtracted P.e P.z f P.a P.b p =
      κ * P.integrate (P.kernel m) f p := by
    unfold subtracted integrate
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (P.slope_integrable (hm.mul hf) hh)
        ((P.slope_integrable hf g).const_mul (m p))]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [kernel,path,shifted]
    rw [slope_prod hm hf,add_sub_cancel_right,← mul_assoc,mul_div_cancel₀ _ κ_ne]
  unfold up dn
  rw [upper_eq P.le hh,lower_eq P.le g]
  unfold traceValue
  rw [Pi.mul_apply,← mul_div_assoc,← sub_div,div_eq_iff κ_ne]
  rw [sub_eq_iff_eq_add.mp he]
  unfold κ
  ring

theorem up_hol (h : P.along f p)
    (hpos : 0 ≤ (P.z p).im)
    (hc : (P.z p).im = 0 → AnalyticAt ℂ f p ∧ (P.z p).re ∈ Ioo P.a P.b) :
    AnalyticAt ℂ (P.up f) p :=
  (upper_hol P.le (P.hol p) h hpos hc).div analyticAt_const κ_ne

theorem dn_hol (h : P.along f p)
    (hneg : (P.z p).im ≤ 0)
    (hc : (P.z p).im = 0 → AnalyticAt ℂ f p ∧ (P.z p).re ∈ Ioo P.a P.b) :
    AnalyticAt ℂ (P.dn f) p :=
  (lower_hol P.le (P.hol p) h hneg hc).div analyticAt_const κ_ne

end PathData

end Oka.Cartan
