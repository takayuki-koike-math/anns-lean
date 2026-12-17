module

public import ANNS.ChapterIII.PolydiscDomain
public import ANNS.ChapterIII.MonomialBound
public import ANNS.ChapterIII.MultiGeometric

/-! # ANNS III.1.23. Absolute and uniform convergence on smaller polydiscs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000

namespace ANNS.ChapterIII.PowerSeries

open Filter Set Metric
open scoped Topology NNReal Classical

open Hardy
variable {ι : Type} [Fintype ι]
variable {D : Set (W ι)} {x : W ι} {R s : ι → ℝ} {f : W ι → ℂ}
    {P : FormalMultilinearSeries ℂ (W ι) ℂ} {c : (ι → ℕ) → ℂ}

theorem blocks_bounded (hP : HasFPowerSeriesAt f P 0) (hf : AnalyticOnNhd ℂ f (closedPolydisc R)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ w ∈ closedPolydisc R, ‖block (coefficients P) k w‖ ≤ C := by
  let _ := isCompact_iff_compactSpace.mp (closedPolydisc_compact R)
  obtain ⟨G,p,_,hp,_,hs⟩ := radial_series hP
    (continuous_subtypeVal : Continuous (fun z : ↥(closedPolydisc R) ↦ z.val))
    (fun _ hz z ↦ hf _ (smul_mem_closedPolydisc z.property hz))
  refine ⟨∑' k, ‖p k‖,tsum_nonneg fun _ ↦ norm_nonneg _,?_⟩
  intro k w hw
  rw [block_coefficients]
  exact (congrArg norm (hp k ⟨w,hw⟩).symm).trans_le
    (((p k).norm_coe_le_norm _).trans (hs.le_tsum k (fun _ _ ↦ norm_nonneg _)))

theorem mono_norm (a : ι → ℕ) (w : W ι) :
    ‖mono a w‖ = ∏ i, ‖w i‖ ^ a i := by
  simp only [mono,norm_prod,norm_pow]

theorem coeff_bound (hP : HasFPowerSeriesAt f P 0) (hR : ∀ i, 0 ≤ R i)
    (hf : AnalyticOnNhd ℂ f (closedPolydisc R)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖coefficients P a‖ * ∏ i, R i ^ a i ≤ C := by
  obtain ⟨C,hC,h⟩ := blocks_bounded hP hf
  refine ⟨C,hC,?_⟩
  intro a
  let k := ∑ i, a i
  have hi : ∀ y, sameRadii (positivePoint R) y →
      ‖polynomialSum (coefficients P) (indices ι k) y‖ ≤ C := by
    intro y hy
    exact h k y (fun i ↦ ((hy i).trans (norm_positivePoint hR i)).le)
  have hh := isolate_bound hi (mem_indices.mpr (rfl : ∑ i, a i = k))
  simpa only [norm_mul,mono_norm,norm_positivePoint hR] using hh

theorem majorant {C : ℝ} (hR : ∀ i, 0 < R i) (hs : ∀ i, 0 ≤ s i)
    (h : ∀ a, ‖c a‖ * ∏ i, R i ^ a i ≤ C) (a : ι → ℕ) (z : W ι) (hz : z ∈ closedPolydisc s) :
    ‖c a * mono a z‖ ≤ C * ∏ i, (s i / R i) ^ a i := by
  rw [norm_mul,mono_norm]
  have he (i : ι) : s i = R i * (s i / R i) := (mul_div_cancel₀ _ (hR i).ne').symm
  calc
    _ ≤ ‖c a‖ * ∏ i, s i ^ a i := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (norm_nonneg _) _)
        fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hz i) _) (norm_nonneg _)
    _ = ‖c a‖ * ∏ i, (R i * (s i / R i)) ^ a i := by simp only [← he]
    _ = (‖c a‖ * ∏ i, R i ^ a i) * ∏ i, (s i / R i)^a i := by
      simp only [mul_pow,Finset.prod_mul_distrib,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h a) (Finset.prod_nonneg fun i _ ↦
      pow_nonneg (div_nonneg (hs i) (hR i).le) _)

end ANNS.ChapterIII.PowerSeries
