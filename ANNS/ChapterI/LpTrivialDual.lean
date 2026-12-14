module

public import ANNS.ChapterI.LpHalving

/-! # ANNS I.6.27(iv): the continuous dual is zero below exponent one

The metric is the actual `dₚ` constructed for I.6.27(i). Appendix pp. 829–830
halves the p-th-power integral, chooses the half with large functional value,
and doubles it. Iteration shrinks the mass by `2^p / 2 < 1` while the functional
value cannot decrease. Continuity at zero gives the contradiction.
-/

@[expose] public section

open Set MeasureTheory Topology Filter
open scoped ENNReal

namespace ANNS.Lp

variable {p : ℝ≥0∞}

/-- A single step of the Appendix construction, with no normalization of the starting vector. -/
theorem exists_contracting_step (hp : 0 < p) (hp1 : p < 1)
    (φ : MeasureTheory.Lp ℂ p unitMeasure →ₗ[ℂ] ℂ) (f : MeasureTheory.Lp ℂ p unitMeasure) :
    ∃ g : MeasureTheory.Lp ℂ p unitMeasure,
      mass g = ((2 : ℝ) ^ p.toReal / 2) * mass f ∧ ‖φ f‖ ≤ ‖φ g‖ := by
  obtain ⟨g, h, hsum, hg, hh⟩ := exists_equal_mass_split hp (hp1.trans ENNReal.one_lt_top).ne f
  have hnorm : ‖φ f‖ ≤ ‖φ g‖ + ‖φ h‖ := by
    rw [← hsum, map_add]
    exact norm_add_le _ _
  have hmass (v : MeasureTheory.Lp ℂ p unitMeasure) (hv : mass v = mass f / 2) :
      mass ((2 : ℂ) • v) = ((2 : ℝ) ^ p.toReal / 2) * mass f := by
    rw [mass_smul, hv]
    norm_num
    ring
  have hvalue (v : MeasureTheory.Lp ℂ p unitMeasure) : ‖φ ((2 : ℂ) • v)‖ = 2 * ‖φ v‖ := by
    rw [map_smul, norm_smul]
    norm_num
  by_cases hbig : ‖φ f‖ ≤ 2 * ‖φ g‖
  · exact ⟨(2 : ℂ) • g, hmass g hg, (hvalue g).symm ▸ hbig⟩
  · refine ⟨(2 : ℂ) • h, hmass h hh, ?_⟩
    rw [hvalue]
    linarith

/-- Every continuous complex-linear functional is zero for the actual small-exponent metric. -/
theorem continuous_dual_eq_zero (hp : 0 < p) (hp1 : p < 1) :
    let _ : MetricSpace (MeasureTheory.Lp ℂ p unitMeasure) := metric hp
    ∀ φ : MeasureTheory.Lp ℂ p unitMeasure →L[ℂ] ℂ, φ = 0 := by
  classical
  dsimp only
  let : MetricSpace (MeasureTheory.Lp ℂ p unitMeasure) := metric hp
  intro φ
  choose g hg hφ using fun f ↦ exists_contracting_step hp hp1 φ.toLinearMap f
  let q : ℝ := (2 : ℝ) ^ p.toReal / 2
  have hq0 : 0 ≤ q := by positivity
  have hpr : p.toReal < 1 := by
    exact_mod_cast (ENNReal.toReal_lt_toReal (hp1.trans ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr hp1
  have hq1 : q < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hpr
    norm_num at h
    dsimp [q]
    linarith
  apply ContinuousLinearMap.ext
  intro f
  change φ f = 0
  let u : ℕ → MeasureTheory.Lp ℂ p unitMeasure := fun n ↦ g^[n] f
  have hu0 : u 0 = f := rfl
  have hus (n : ℕ) : u (n + 1) = g (u n) := Function.iterate_succ_apply' _ _ _
  have hm (n : ℕ) : mass (u n) = q ^ n * mass f := by
    induction n with
    | zero => simp only [hu0, pow_zero, one_mul]
    | succ n ih => rw [hus, hg, ih, pow_succ']; ring
  have hv (n : ℕ) : ‖φ f‖ ≤ ‖φ (u n)‖ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [hus]; exact ih.trans (hφ (u n))
  have hd (n : ℕ) : (metric hp).dist (u n) 0 = mass (u n) := by
    rw [metric_dist, ite_eq_right (not_le_of_gt hp1), sub_zero]
    rfl
  have hmzero : Tendsto (fun n ↦ q ^ n * mass f) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (mass f)
  have huzero : Tendsto u atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [hd, hm] using hmzero
  have hφzero : Tendsto (fun n ↦ ‖φ (u n)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, norm_zero] using (φ.continuous.tendsto 0 |>.comp huzero).norm
  exact norm_le_zero_iff.mp (ge_of_tendsto hφzero (Eventually.of_forall hv))

end ANNS.Lp

namespace ANNS.ChapterI

/-- I.6.27(iv): the dual of Lᵖ([0,1]) with the specified `dₚ` topology is zero for `0 < p < 1`. -/
theorem mini_6_27_iv {p : ℝ≥0∞} (hp : 0 < p) (hp1 : p < 1) :
    let _ : MetricSpace (MeasureTheory.Lp ℂ p Lp.unitMeasure) := Lp.metric hp
    ∀ φ : MeasureTheory.Lp ℂ p Lp.unitMeasure →L[ℂ] ℂ, φ = 0 :=
  Lp.continuous_dual_eq_zero hp hp1

end ANNS.ChapterI
