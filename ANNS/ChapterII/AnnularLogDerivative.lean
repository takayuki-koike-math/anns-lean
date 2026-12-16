module

public import ANNS.ChapterII.NormalizedLogWinding
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # ANNS Exercise II.2, Appendix p.885. Differentiate the continuous lift of an exponential path on each open subinterval. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.AnnularExponential

open scoped Topology
open Set Filter MeasureTheory unitInterval ANNS.LineClass ANNS.AlgebraicTopology

theorem lift_derivative {F G : ℝ → ℂ} {x : ℝ} {v : ℂ}
    (hF : HasDerivAt F v x) (hG : ContinuousAt G x)
    (he : ∀ᶠ y in 𝓝 x, Complex.exp (G y) = F y) :
    HasDerivAt G (v / F x) x := by
  have hx := he.self_of_nhds
  have hn : F x ≠ 0 := hx ▸ Complex.exp_ne_zero _
  let W (y : ℝ) := F y / F x
  have hw : W x = 1 := div_self hn
  have hd : HasDerivAt W (v / F x) x := hF.div_const _
  have hw' : W x ∈ Complex.slitPlane := hw.symm ▸ Complex.one_mem_slitPlane
  have hl := (Complex.hasStrictDerivAt_log hw').hasDerivAt.comp x hd
  have h : HasDerivAt (fun y ↦ Complex.log (W y) + G x) (v / F x) x := by
    simpa only [hw,inv_one,one_mul,Function.comp_def] using hl.add_const (G x)
  apply h.congr_of_eventuallyEq
  have him : ContinuousAt (fun y ↦ (G y - G x).im) x :=
    Complex.continuous_im.continuousAt.comp (hG.sub (continuousAt_const (y := G x)))
  have hs : ∀ᶠ y in 𝓝 x, (G y - G x).im ∈ Ioo (-Real.pi) Real.pi :=
    him.eventually (Ioo_mem_nhds
      (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [he,hs] with y hy hy'
  have eq : W y = Complex.exp (G y - G x) := by
    rw [Complex.exp_sub,hy,hx]
  rw [eq,Complex.log_exp hy'.1 hy'.2.le,sub_add_cancel]

def stretch (G : C(I,ℂ)) (b y : ℝ) : ℂ :=
  G (projIcc 0 1 zero_le_one (y / b)) * period

theorem continuous_stretch (G : C(I,ℂ)) (b : ℝ) : Continuous (stretch G b) :=
  (G.continuous.comp (continuous_projIcc.comp (continuous_id.div_const _))).mul continuous_const

theorem stretch_apply (G : C(I,ℂ)) {b : ℝ} (hb : 0 < b) (t : I) :
    stretch G b (b * t.val) = G t * period := by
  rw [stretch,mul_div_cancel_left₀ _ hb.ne',projIcc_of_mem _ t.property]

end ANNS.ChapterII.AnnularExponential
