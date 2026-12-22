module

public import ANNS.ChapterIII.TangentIndexFactor
public import Mathlib.Analysis.Analytic.Order

/-! # ANNS v1.2 p.517, III.2.178. The index of the real part of a metric dual -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 720000

open Set Filter unitInterval ANNS.AlgebraicTopology
open scoped Topology Classical Real ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.TangentIndex


variable {F f h : ℂ → ℂ} {a : ℂ} {m : ℕ}

/-- The direction of the real part is the conjugate direction of the 1-form,
weighted by the inverse Hermitian coefficient and the real-part factor 1/2. -/
theorem metric_dual_index (hf : AnalyticAt ℂ f a) (hm : analyticOrderAt f a = m)
    (hh : ∀ᶠ z in 𝓝 a, ContinuousAt h z) (ha : h a ≠ 0)
    (hF : ∀ᶠ z in 𝓝 a, F z = (1/2:ℂ) * conj (f z / h z)) :
    HasIndex F a (-(m:ℤ)) := by
  obtain ⟨g,hg,hg₀,he⟩ := hf.analyticOrderAt_eq_natCast.mp hm
  let u (z : ℂ) := (1/2:ℂ) * conj (g z / h z)
  have hu : u a ≠ 0 := by
    exact mul_ne_zero (by norm_num) (fun h ↦ div_ne_zero hg₀ ha
      ((starRingEnd ℂ).injective (h.trans (map_zero _).symm)))
  have hc : ∀ᶠ z in 𝓝 a, ContinuousAt u z := by
    filter_upwards [hg.eventually_analyticAt,hh,hh.self_of_nhds.eventually_ne ha]
      with z hz ht hn
    exact continuousAt_const.mul (hz.continuousAt.div ht hn).star
  refine of_conjugate_factor hc hu ?_
  filter_upwards [he,hF] with z hz ht
  dsimp only [u]
  rw [ht,hz,smul_eq_mul,mul_div_assoc,map_mul,map_pow]
  ring

end ANNS.ChapterIII.ComplexGeometry.TangentIndex
