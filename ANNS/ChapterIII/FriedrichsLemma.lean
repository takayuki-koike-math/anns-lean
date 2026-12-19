module

public import ANNS.ChapterIII.FriedrichsVanishing
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # ANNS III.2.107. Local Friedrichs lemma for arbitrary finite systems with variable coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory LineDeriv
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace ANNS.ChapterIII.Friedrichs
open L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : E → ℝ} {ε : ℝ}


variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
    {d : D → E} {a : D → J → I → Factor E}
    {u y : I → Lp ℂ 2 μ} {w v : J → Lp ℂ 2 μ}


theorem exists_probe (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ K : E → ℝ, ContDiff ℝ 1 K ∧ HasCompactSupport K ∧ (∫ t,K t ∂μ) = 1 := by
  have hb : (0 : E) ∈ Metric.ball (0 : E) 1 := Metric.mem_ball_self zero_lt_one
  obtain ⟨f,hf,hv,hb',he⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    Metric.isOpen_ball isClosed_singleton (singleton_subset_iff.mpr hb)
  have hc : HasCompactSupport f := .of_support_subset_isCompact (isCompact_closedBall (0 : E) 1)
    (by rw [hb']; exact Metric.ball_subset_closedBall)
  have hp : 0 < ∫ t, f t ∂μ := hf.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
    (fun x ↦ (hv (mem_range_self x)).1) (((he 0).mp rfl).trans_ne one_ne_zero)
  refine ⟨fun t ↦ (∫ z, f z ∂μ)⁻¹ * f t,contDiff_const.mul (by simpa using hf),
    hc.mul_left,?_⟩
  rw [integral_const_mul,inv_mul_cancel₀ hp.ne']

theorem vanishing
    {U : ℕ → I → Lp ℂ 2 μ} {V : ℕ → J → Lp ℂ 2 μ}
    (h : ∀ n, System d a (U n) (V n) w y)
    (ht : ∀ i, Tendsto (fun n ↦ U n i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ j,⟪V n j,w j⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨_,hK,hs,hn⟩ := exists_probe μ
  exact vanishing_with_kernel hK hs hn h ht

end ANNS.ChapterIII.Friedrichs
