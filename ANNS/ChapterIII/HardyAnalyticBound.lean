module

public import ANNS.ChapterIII.HardySeries

/-! # ANNS III.1, formulas (117) and (130). Passage from polynomials to analytic functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {f : W ι → ℂ} {P : FormalMultilinearSeries ℂ (W ι) ℂ} {r ρ : ℝ}

theorem hasSum_blocks (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hP : HasFPowerSeriesAt f P 0) {v : W ι} (hv : ‖v‖ ≤ r) :
    HasSum (fun k ↦ block (coefficients P) k v) (f v) := by
  have h (z : ℂ) (hz : ‖z‖ ≤ 1) (_ : Unit) : AnalyticAt ℂ f (z • v) := by
    apply hf
    rw [mem_closedBall,dist_zero_right,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hv
  have hw := PowerSeries.radial_uniform hP (u := fun _ : Unit ↦ v) continuous_const h
  simp_rw [block_coefficients]
  exact hw.tendsto_at ()

theorem energy_sub_truncation (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hP : HasFPowerSeriesAt f P 0) (K : Finset ℕ) :
    energy r (f - truncation (coefficients P) K) =
      energy r f - energy r (truncation (coefficients P) K) := by
  let c := coefficients P
  obtain ⟨F,b,hF,hb,h,_⟩ := series_boundary hr hf hP
  have ht : Tendsto (fun L : Finset ℕ ↦ ∑ k ∈ L, b k) atTop (𝓝 F) := h
  have hw := ht.sub (tendsto_const_nhds (x := ∑ k ∈ K, b k))
  have hT (J : Finset ℕ) (z : S ι) : (∑ k ∈ J, b k) z = truncation c J (r • z.val) := by
    simp only [ContinuousMap.sum_apply,hb,truncation,c]
  have h1 := tendsto_energy (g := fun L ↦ truncation c L - truncation c K)
    (f := f - truncation c K) hr hw (fun L z ↦ by simp only [ContinuousMap.sub_apply,hT,
      Pi.sub_apply]) (fun z ↦ by simp only [ContinuousMap.sub_apply,hF,hT,Pi.sub_apply])
  have h2 := (tendsto_energy hr ht hT hF).sub
    (tendsto_const_nhds (x := energy r (truncation c K)))
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop K] with L hL
  have he : truncation c L - truncation c K = truncation c (L \ K) := by
    funext v
    rw [Pi.sub_apply,truncation,truncation,truncation,Finset.sum_sdiff_eq_sub hL]
  change energy r (truncation c L) - _ = _
  rw [he,truncation_energy,truncation_energy,truncation_energy,Finset.sum_sdiff_eq_sub hL]

theorem formula_117 (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hP : HasFPowerSeriesAt f P 0) (K : Finset ℕ) :
    energy r (truncation (coefficients P) K) ≤ energy r f ∧
      energy r (f - truncation (coefficients P) K) ≤ energy r f := by
  have e := energy_sub_truncation hr hf hP K
  exact ⟨sub_nonneg.mp (e ▸ energy_nonneg hr _),e.trans_le (sub_le_self _ (energy_nonneg hr _))⟩

theorem formula_130_sq [Nonempty ι] (hρ : 0 ≤ ρ) (hr : ρ < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) {v : W ι} (hv : ‖v‖ ≤ ρ) :
    ‖f v‖ ^ 2 ≤ energy r f * evalBoundSq ι r ρ := by
  have hp := hρ.trans hr.le
  obtain ⟨P,hP⟩ := hf 0 (mem_closedBall_self hp)
  have h1 : Tendsto (fun K ↦ truncation (coefficients P) K v) atTop (𝓝 (f v)) :=
    hasSum_blocks hf hP (hv.trans hr.le)
  have h2 : Tendsto (fun K ↦ energy r (truncation (coefficients P) K)) atTop
      (𝓝 (energy r f)) := by
    simp_rw [truncation_energy]
    exact formula_114 hp hf hP
  exact le_of_tendsto_of_tendsto' (h1.norm.pow 2) (h2.mul_const _)
    (fun K ↦ truncation_bound _ K hρ hr hv)

theorem formula_130 [Nonempty ι] (hρ : 0 ≤ ρ) (hr : ρ < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) {v : W ι} (hv : ‖v‖ ≤ ρ) :
    ‖f v‖ ≤ Real.sqrt (evalBoundSq ι r ρ) * Real.sqrt (energy r f) := by
  have h := Real.sqrt_le_sqrt (formula_130_sq hρ hr hf hv)
  rwa [Real.sqrt_sq (norm_nonneg _),mul_comm,Real.sqrt_mul (evalBoundSq_pos hρ hr).le] at h

end ANNS.ChapterIII.Hardy
