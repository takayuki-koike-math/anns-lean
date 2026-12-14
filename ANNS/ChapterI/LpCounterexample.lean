module

public import ANNS.ChapterI.LpMetric

/-! # ANNS I.6.27(iii): the actual half-interval counterexample

As in Appendix p. 829, use the indicators of `[0,1/2]` and `(1/2,1]`.
The ambient measure is Lebesgue measure restricted to `[0,1]`, so these are
actual elements of the requested Lᵖ space, with almost-everywhere identification.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace ANNS.Lp

/-- Lebesgue measure on the unit interval, represented as a restricted measure on ℝ. -/
noncomputable def unitMeasure : MeasureTheory.Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance unitMeasure_finite : IsFiniteMeasure unitMeasure := ⟨by simp [unitMeasure]⟩

/-- The first half-interval indicator in the Appendix. -/
noncomputable def leftHalf (p : ℝ≥0∞) : MeasureTheory.Lp ℂ p unitMeasure :=
  indicatorConstLp p measurableSet_Icc (measure_ne_top _ _) 1
    (s := Icc (0 : ℝ) (1 / 2))

/-- The second half-interval indicator in the Appendix. -/
noncomputable def rightHalf (p : ℝ≥0∞) : MeasureTheory.Lp ℂ p unitMeasure :=
  indicatorConstLp p measurableSet_Ioc (measure_ne_top _ _) 1
    (s := Ioc (1 / 2 : ℝ) 1)

/-- The indicator of the whole interval. -/
noncomputable def wholeInterval (p : ℝ≥0∞) : MeasureTheory.Lp ℂ p unitMeasure :=
  indicatorConstLp p measurableSet_Icc (measure_ne_top _ _) 1 (s := Icc (0 : ℝ) 1)

/-- The two half-interval classes add to the full-interval class. -/
theorem halves_add (p : ℝ≥0∞) : leftHalf p + rightHalf p = wholeInterval p := by
  apply MeasureTheory.Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_add (leftHalf p) (rightHalf p),
    indicatorConstLp_coeFn (p := p) (hs := measurableSet_Icc) (hμs := measure_ne_top unitMeasure
      (Icc (0 : ℝ) (1 / 2))) (c := (1 : ℂ)),
    indicatorConstLp_coeFn (p := p) (hs := measurableSet_Ioc) (hμs := measure_ne_top unitMeasure
      (Ioc (1 / 2 : ℝ) 1)) (c := (1 : ℂ)),
    indicatorConstLp_coeFn (p := p) (hs := measurableSet_Icc) (hμs := measure_ne_top unitMeasure
      (Icc (0 : ℝ) 1)) (c := (1 : ℂ))] with x hadd hl hr hw
  rw [hadd, Pi.add_apply]
  change (indicatorConstLp p measurableSet_Icc (measure_ne_top unitMeasure
    (Icc (0 : ℝ) (1 / 2))) (1 : ℂ)) x +
    (indicatorConstLp p measurableSet_Ioc (measure_ne_top unitMeasure
    (Ioc (1 / 2 : ℝ) 1)) (1 : ℂ)) x =
    (indicatorConstLp p measurableSet_Icc (measure_ne_top unitMeasure
    (Icc (0 : ℝ) 1)) (1 : ℂ)) x
  rw [hl, hr, hw]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · by_cases hh : x ≤ 1 / 2
    · rw [indicator_of_mem (show x ∈ Icc (0 : ℝ) (1 / 2) from ⟨hx.1, hh⟩),
        indicator_of_notMem (show x ∉ Ioc (1 / 2 : ℝ) 1 from fun h ↦ (not_lt_of_ge hh) h.1),
        indicator_of_mem hx, add_zero]
    · rw [indicator_of_notMem (show x ∉ Icc (0 : ℝ) (1 / 2) from fun h ↦ hh h.2),
        indicator_of_mem (show x ∈ Ioc (1 / 2 : ℝ) 1 from ⟨lt_of_not_ge hh, hx.2⟩),
        indicator_of_mem hx, zero_add]
  · have hlx : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
    have hrx : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.1], h.2⟩
    rw [indicator_of_notMem hlx, indicator_of_notMem hrx, indicator_of_notMem hx, add_zero]

/-- Exact masses of the half intervals and of the full interval. -/
theorem interval_measures :
    unitMeasure.real (Icc (0 : ℝ) (1 / 2)) = 1 / 2 ∧
    unitMeasure.real (Ioc (1 / 2 : ℝ) 1) = 1 / 2 ∧
    unitMeasure.real (Icc (0 : ℝ) 1) = 1 := by
  have hl : Icc (0 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) (1 / 2) :=
    inter_eq_left.mpr (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
  have hr : Ioc (1 / 2 : ℝ) 1 ∩ Icc (0 : ℝ) 1 = Ioc (1 / 2 : ℝ) 1 :=
    inter_eq_left.mpr (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  norm_num [measureReal_def, unitMeasure, MeasureTheory.Measure.restrict_apply,
    measurableSet_Icc, measurableSet_Ioc, hl, hr]

/-- The exact quasi-norms in the Appendix's counterexample. -/
theorem half_norms {p : ℝ≥0∞} (hp : 0 < p) (hp1 : p < 1) :
    ‖leftHalf p‖ = (1 / 2 : ℝ) ^ (1 / p.toReal) ∧
    ‖rightHalf p‖ = (1 / 2 : ℝ) ^ (1 / p.toReal) ∧ ‖wholeInterval p‖ = 1 := by
  have hpt : p ≠ ∞ := (hp1.trans ENNReal.one_lt_top).ne
  simp only [leftHalf, rightHalf, wholeInterval, norm_indicatorConstLp hp.ne' hpt,
    norm_one, one_mul, interval_measures.1, interval_measures.2.1,
    interval_measures.2.2, Real.one_rpow, and_self]

/-- For every exponent below one, these two actual functions violate the triangle inequality. -/
theorem halves_violate_triangle {p : ℝ≥0∞} (hp : 0 < p) (hp1 : p < 1) :
    ‖leftHalf p‖ + ‖rightHalf p‖ < ‖leftHalf p + rightHalf p‖ := by
  obtain ⟨hl, hr, hw⟩ := half_norms hp hp1
  rw [halves_add, hl, hr, hw]
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' (hp1.trans ENNReal.one_lt_top).ne
  have hp2 : p.toReal < 1 := by exact_mod_cast (ENNReal.toReal_lt_toReal
    (hp1.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr hp1
  have he : 1 < 1 / p.toReal := (lt_div_iff₀ hp0).mpr (by simpa using hp2)
  have hh := Real.rpow_lt_self_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) he
  linarith

end ANNS.Lp

namespace ANNS.ChapterI

/-- I.6.27(iii), with explicit counterexample classes rather than an assumed failure. -/
theorem mini_6_27_iii {p : ℝ≥0∞} (hp : 0 < p) (hp1 : p < 1) :
    ∃ f g : MeasureTheory.Lp ℂ p Lp.unitMeasure, ‖f + g‖ > ‖f‖ + ‖g‖ :=
  ⟨Lp.leftHalf p, Lp.rightHalf p, Lp.halves_violate_triangle hp hp1⟩

end ANNS.ChapterI
