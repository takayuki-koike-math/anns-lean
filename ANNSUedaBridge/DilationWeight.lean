module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.Order

/-! # ANNS IV.3.3. Taylor coefficients of a jet primitive. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Metric
namespace Homogeneous
variable {f g b w c : ℂ → ℂ} {n : ℕ}

/-- Weight n of a holomorphic function on a dilation line. -/
def coeff (n : ℕ) (f : ℂ → ℂ) := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

theorem coeff_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : (fun t => f t + g t) =ᶠ[𝓝 0] b) : coeff n f + coeff n g = coeff n b := by
  unfold coeff
  rw [← mul_add,← h.iteratedDeriv_eq n,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt]

theorem coeff_zero_of_factor (hw : AnalyticAt ℂ w 0) (hc : AnalyticAt ℂ c 0)
    (h : w 0 = 0) (e : f =ᶠ[𝓝 0] w ^ (n+1) * c) : coeff n f = 0 := by
  have hw' : 1 ≤ analyticOrderAt w 0 :=
    Order.one_le_iff_ne_zero.mpr (hw.analyticOrderAt_ne_zero.mpr h)
  have hs : ((n+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (w ^ (n+1) * c) 0 := by
    rw [analyticOrderAt_mul (hw.pow _) hc,analyticOrderAt_pow hw]
    exact le_trans (by simpa only [nsmul_eq_mul,mul_one] using
      (nsmul_le_nsmul_right hw' (n+1))) le_self_add
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    ((hw.pow (n+1)).mul hc)).mp hs n (Nat.lt_succ_self _)
  unfold coeff
  rw [e.iteratedDeriv_eq,hz,mul_zero]

theorem coeff_primitive (hb : AnalyticAt ℂ b 0) (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hw : AnalyticAt ℂ w 0) (hc : AnalyticAt ℂ c 0)
    (h : w 0 = 0)
    (e : (fun t => b t - f t - g t) =ᶠ[𝓝 0] w ^ (n+1) * c) :
    coeff n b = coeff n f + coeff n g := by
  have he := coeff_zero_of_factor hw hc h e
  unfold coeff at *
  rw [iteratedDeriv_fun_sub (hb.fun_sub hf).contDiffAt hg.contDiffAt,
    iteratedDeriv_fun_sub hb.contDiffAt hf.contDiffAt,mul_sub,mul_sub] at he
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he)

end Homogeneous
end
end ANNS.ChapterIV.JetTopology
