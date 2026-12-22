module

public import ANNS.ChapterIII.RiemannMapMontel
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # ANNS III.3.26. Linearization from a bounded invariant neighborhood

The averages are bounded on the interior of the invariant set. The domain need
not be connected, and the iterates need only be defined on the invariant set.
-/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

namespace Averages

variable {f : ℂ → ℂ} {K : Set ℂ} {μ z : ℂ}

def term (f : ℂ → ℂ) (μ : ℂ) (i : ℕ) (z : ℂ) : ℂ :=
  (μ ^ i)⁻¹ * f^[i] z

def mean (f : ℂ → ℂ) (μ : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (↑(n + 1) : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), term f μ i z

theorem analytic_iterate (hf : AnalyticOnNhd ℂ f K) (hi : MapsTo f K K) (i : ℕ) :
    AnalyticOnNhd ℂ f^[i] K := by
  induction i with
  | zero => exact fun _ _ => analyticAt_id
  | succ i ih =>
    rw [Function.iterate_succ']
    exact fun x hx => (hf _ (hi.iterate i hx)).comp (ih x hx)

theorem analytic_mean (hf : AnalyticOnNhd ℂ f K) (hi : MapsTo f K K) (n : ℕ) :
    AnalyticOnNhd ℂ (mean f μ n) K := by
  intro x hx
  unfold mean
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ ?_)
  exact fun i _ => analyticAt_const.mul (analytic_iterate hf hi i x hx)

theorem mean_zero (h0 : f 0 = 0) (n : ℕ) : mean f μ n 0 = 0 := by
  simp [mean, term, Function.iterate_fixed h0]

theorem mean_deriv (h0 : f 0 = 0) (hd : HasDerivAt f μ 0) (hm : μ ≠ 0) (n : ℕ) :
    deriv (mean f μ n) 0 = 1 := by
  have ht (i : ℕ) : HasDerivAt (term f μ i) 1 0 := by
    simpa only [term, inv_mul_cancel₀ (pow_ne_zero i hm)] using!
      (HasDerivAt.iterate 0 hd h0 i).const_mul ((μ ^ i)⁻¹)
  have hh := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (fun i _ => ht i)
  have hN : (↑(n+1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (((hh.const_mul (↑(n+1) : ℂ)⁻¹).deriv).trans (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hN]))

theorem norm_term (hm : ‖μ‖ = 1) (z : ℂ) (i : ℕ) :
    ‖term f μ i z‖ = ‖f^[i] z‖ := by
  simp [term, norm_inv, norm_pow, hm]

theorem mean_bound (hm : ‖μ‖ = 1) (hi : MapsTo f K K) {C : ℝ} (hc : ∀ x ∈ K, ‖x‖ ≤ C)
    (hz : z ∈ K) (n : ℕ) : ‖mean f μ n z‖ ≤ C := by
  have hN : 0 < (↑(n+1) : ℝ) := by positivity
  rw [mean, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), C := Finset.sum_le_sum fun i _ => by
      rw [norm_term hm]
      exact hc _ (hi.iterate i hz)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem defect (hm : μ ≠ 0) (n : ℕ) :
    mean f μ n (f z) - μ * mean f μ n z =
      (↑(n+1) : ℂ)⁻¹ * (μ * (term f μ (n+1) z - z)) := by
  have ht (i : ℕ) : term f μ i (f z) = μ * term f μ (i + 1) z := by
    rw [term, term, Function.iterate_succ_apply, pow_succ, mul_inv_rev, ← mul_assoc,
      ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  unfold mean
  simp_rw [ht]
  rw [← Finset.mul_sum, Finset.sum_range_succ' (fun i => term f μ i z), Finset.sum_range_succ,
    show term f μ 0 z = z by simp [term]]
  ring

theorem defect_zero (hm : ‖μ‖ = 1) (hi : MapsTo f K K) {C : ℝ} (hc : ∀ x ∈ K, ‖x‖ ≤ C)
    (hz : z ∈ K) :
    Tendsto (fun n => mean f μ n (f z) - μ * mean f μ n z) atTop (𝓝 0) := by
  have hm' : μ ≠ 0 := norm_ne_zero_iff.mp (hm.trans_ne one_ne_zero)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hb : Tendsto (fun n : ℕ => (↑(n+1) : ℝ)⁻¹ * (C + C)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, one_div, zero_mul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (C + C)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hb
  rw [defect hm', norm_mul, norm_inv, Complex.norm_natCast, norm_mul, hm, one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hc z hz))
  rw [norm_term hm]
  exact hc _ (hi.iterate (n+1) hz)

end Averages

open Averages

/-- III.3.26, the direction which does not require irrationality, connectedness,
fullness, injectivity or backward invariance. -/
theorem schroeder_of_interior {f : ℂ → ℂ} {K : Set ℂ} {μ : ℂ}
    (hf : AnalyticOnNhd ℂ f K) (h0 : f 0 = 0) (hd : deriv f 0 = μ) (hm : ‖μ‖ = 1)
    (hb : Bornology.IsBounded K) (hi : MapsTo f K K) (hz : 0 ∈ interior K) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ deriv h 0 = 1 ∧
      ∀ᶠ z in 𝓝 0, h (f z) = μ * h z := by
  obtain ⟨C, hc⟩ := hb.exists_norm_le
  have ha (n : ℕ) : AnalyticOnNhd ℂ (mean f μ n) (interior K) :=
    (analytic_mean hf hi n).mono interior_subset
  obtain ⟨h, φ, hφ, hh, ht⟩ := Uniformization.montel isOpen_interior ha
    (fun _ hs _ => ⟨C, fun i z hz => mean_bound hm hi hc (interior_subset (hs hz)) i⟩)
  have hff : HasDerivAt f μ 0 := hd ▸ (hf 0 (interior_subset hz)).differentiableAt.hasDerivAt
  have hn := isOpen_interior.mem_nhds hz
  refine ⟨h, hh 0 hz, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (ht.tendsto_at hz) ?_
    simp only [Function.comp_apply, mean_zero h0]
    exact tendsto_const_nhds
  · have ht' := ht.deriv (Eventually.of_forall fun n => (ha (φ n)).differentiableOn)
      isOpen_interior
    refine tendsto_nhds_unique (ht'.tendsto_at hz) ?_
    have hmn : μ ≠ 0 := norm_ne_zero_iff.mp (hm.trans_ne one_ne_zero)
    simp only [Function.comp_apply, mean_deriv h0 hff hmn]
    exact tendsto_const_nhds
  · have ht0 : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [h0] using hff.continuousAt.tendsto
    filter_upwards [hn, ht0 hn] with z hz hzf
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique ((ht.tendsto_at hzf).sub ((ht.tendsto_at hz).const_mul μ))
      ((defect_zero hm hi hc (interior_subset hz)).comp hφ.tendsto_atTop)

end ANNS.ChapterIII.Dynamics.Perez
