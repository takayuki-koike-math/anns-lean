module

public import ANNS.ChapterI.PeriodicLocalData
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The standard ANNS mollifier sequence `(k+1)^d theta ((k+1) x)`

For any smooth compact nonnegative kernel of integral one supported in the
unit ball, every scaled kernel has integral one and shrinking support.
The scaling of Haar volume is taken from mathlib's finite-dimensional
change of variables theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ContDiff

namespace ANNS.ScaledMollifiers

def dilation (k : ℕ) : ℝ := (k : ℝ)+1
theorem dilation_pos (k : ℕ) : 0 < dilation k := by unfold dilation; positivity
def radius (k : ℕ) : ℝ := 1/dilation k

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def kernel (θ : E → ℝ) (k : ℕ) (x : E) : ℝ :=
  dilation k ^ Module.finrank ℝ E * θ (dilation k • x)

theorem smooth {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (k : ℕ) :
    ContDiff ℝ ∞ (kernel θ k) :=
  contDiff_const.mul (hθ.comp (contDiff_id.const_smul (dilation k)))

theorem compact {θ : E → ℝ} (hθ : HasCompactSupport θ) (k : ℕ) :
    HasCompactSupport (kernel θ k) := by
  have h := hθ.comp_homeomorph
    (Homeomorph.smul (Units.mk0 (dilation k) (dilation_pos k).ne') : E ≃ₜ E)
  exact h.mul_left

theorem nonneg {θ : E → ℝ} (hθ : ∀ x,0 ≤ θ x) (k : ℕ) (x : E) :
    0 ≤ kernel θ k x := mul_nonneg (pow_nonneg (dilation_pos k).le _) (hθ _)

theorem support_bound {θ : E → ℝ} (hθ : ∀ x,θ x ≠ 0 → ‖x‖ ≤ 1)
    (k : ℕ) (x : E) (hx : kernel θ k x ≠ 0) : ‖x‖ ≤ radius k := by
  have h := hθ (dilation k • x) (mul_ne_zero_iff.mp hx).2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (dilation_pos k)] at h
  exact (le_div_iff₀ (dilation_pos k)).mpr (by simpa only [mul_comm] using h)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem mass {θ : E → ℝ} (hθ : ∫ x,θ x ∂μ=1) (k : ℕ) :
    ∫ x,kernel θ k x ∂μ=1 := by
  unfold kernel
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg μ θ (dilation k)
    (hR := (dilation_pos k).le),hθ,smul_eq_mul,mul_one]
  exact mul_inv_cancel₀ (pow_ne_zero _ (dilation_pos k).ne')

end ANNS.ScaledMollifiers

namespace ANNS.ComplexTorusNative
open WeakWirtinger ScaledMollifiers

theorem scaledMollifier_graph_tendsto {n : ℕ} {θ : Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    (hn : ∀ x,0 ≤ θ x) (hm : ∫ x,θ x=1) (hb : ∀ x,θ x ≠ 0 → ‖x‖ ≤ 1)
    (u : TorusL2.Space (2*n)) (v : Fin n → TorusL2.Space (2*n))
    (hw : ∀ j,LocalWeakWirtinger.HasDbarOn univ
      (ComplexTorus.lift (u : _ → ℂ)) (ComplexTorus.lift (v j : _ → ℂ)) j) :
    Tendsto (fun k ↦ (toL2 n (smoothMollify (smooth hc k) (compact hs k) u),
      fun j ↦ toL2 n (dbar j (smoothMollify (smooth hc k) (compact hs k) u))))
      atTop (𝓝 (u,v)) :=
  smoothMollify_graph_tendsto (kernel θ) (smooth hc) (compact hs) (nonneg hn)
    (mass volume hm) atTop radius radius_tendsto (support_bound hb) u v hw

theorem scaledMollifier_compact_graph_tendsto {n : ℕ} {θ : Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    (hn : ∀ x,0 ≤ θ x) (hm : ∫ x,θ x=1) (hb : ∀ x,θ x ≠ 0 → ‖x‖ ≤ 1)
    (u : TorusL2.Space (2*n)) (v : Fin n → TorusL2.Space (2*n))
    (hw : ∀ j,LocalWeakWirtinger.HasDbarOn univ
      (ComplexTorus.lift (u : _ → ℂ)) (ComplexTorus.lift (v j : _ → ℂ)) j)
    {K : Set (Space n)} (hK : IsCompact K) :
    Tendsto (fun k ↦ (ComplexTorus.compactLift hK (toL2 n (smoothMollify (smooth hc k) (compact hs k) u)),
      fun j ↦ ComplexTorus.compactLift hK (toL2 n (dbar j (smoothMollify (smooth hc k) (compact hs k) u)))))
      atTop (𝓝 (ComplexTorus.compactLift hK u,fun j ↦ ComplexTorus.compactLift hK (v j))) := by
  simp_rw [smoothMollify_dbar _ _ _ _ _ (hw _)]
  exact (ComplexTorus.periodize_compact_tendsto (kernel θ) (smooth hc) (compact hs) (nonneg hn)
    (mass volume hm) atTop radius radius_tendsto (support_bound hb) u hK).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun j ↦ ComplexTorus.periodize_compact_tendsto
        (kernel θ) (smooth hc) (compact hs) (nonneg hn) (mass volume hm)
        atTop radius radius_tendsto (support_bound hb) (v j) hK))

end ANNS.ComplexTorusNative
