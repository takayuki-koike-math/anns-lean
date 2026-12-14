module

public import ANNS.ChapterI.LpCounterexample

/-! # The integral-halving step in ANNS I.6.27(iv)

This follows Appendix pp. 829–830: the cumulative integral of `|f|^p` is
continuous on the unit interval and therefore takes half of its total value.
-/

@[expose] public section

open Set MeasureTheory Topology
open scoped ENNReal

namespace ANNS.Lp

variable {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X} {p : ℝ≥0∞}

/-- The mass is the ordinary integral of the p-th power for positive finite exponents. -/
theorem mass_eq_integral (hp : 0 < p) (hpt : p ≠ ∞) (f : MeasureTheory.Lp ℂ p μ) :
    mass f = ∫ x, ‖f x‖ ^ p.toReal ∂μ := by
  change lpNorm f p μ ^ p.toReal = _
  rw [lpNorm_eq_integral_norm_rpow_toReal hp.ne' hpt (MeasureTheory.Lp.aestronglyMeasurable f)]
  exact Real.rpow_inv_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (ENNReal.toReal_pos hp.ne' hpt).ne'

/-- Cut a genuine Lᵖ class by a measurable set. -/
noncomputable def cut (f : MeasureTheory.Lp ℂ p μ) (s : Set X) (hs : MeasurableSet s) :
    MeasureTheory.Lp ℂ p μ :=
  ((MeasureTheory.Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)

/-- The representative of a cut agrees almost everywhere with the indicator product. -/
theorem cut_coe (f : MeasureTheory.Lp ℂ p μ) (s : Set X) (hs : MeasurableSet s) :
    cut f s hs =ᵐ[μ] s.indicator f := MemLp.coeFn_toLp _

/-- The two complementary cuts recover the original class. -/
theorem cut_add_compl (f : MeasureTheory.Lp ℂ p μ) (s : Set X) (hs : MeasurableSet s) :
    cut f s hs + cut f sᶜ hs.compl = f := by
  apply MeasureTheory.Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_add (cut f s hs) (cut f sᶜ hs.compl),
    cut_coe f s hs, cut_coe f sᶜ hs.compl] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]
  by_cases hx : x ∈ s <;> simp [hx]

/-- Cutting the Lᵖ class restricts its p-th-power integral. -/
theorem mass_cut (hp : 0 < p) (hpt : p ≠ ∞) (f : MeasureTheory.Lp ℂ p μ)
    (s : Set X) (hs : MeasurableSet s) :
    mass (cut f s hs) = ∫ x in s, ‖f x‖ ^ p.toReal ∂μ := by
  rw [mass_eq_integral hp hpt, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [cut_coe f s hs] with x hx
  rw [hx]
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs]
  · simp only [indicator_of_notMem hxs, norm_zero,
      Real.zero_rpow (ENNReal.toReal_pos hp.ne' hpt).ne']

/-- The masses of complementary cuts add, with equality rather than a triangle estimate. -/
theorem mass_cut_add_compl (hp : 0 < p) (hpt : p ≠ ∞) (f : MeasureTheory.Lp ℂ p μ)
    (s : Set X) (hs : MeasurableSet s) :
    mass (cut f s hs) + mass (cut f sᶜ hs.compl) = mass f := by
  rw [mass_cut hp hpt, mass_cut hp hpt, mass_eq_integral hp hpt]
  exact integral_add_compl hs ((MeasureTheory.Lp.memLp f).integrable_norm_rpow hp.ne' hpt)

/-- Appendix pp. 829–830: every Lᵖ class on the unit interval splits into two classes
of exactly half the p-th-power integral. This is proved by continuity and the IVT. -/
theorem exists_equal_mass_split (hp : 0 < p) (hpt : p ≠ ∞)
    (f : MeasureTheory.Lp ℂ p unitMeasure) :
    ∃ g h : MeasureTheory.Lp ℂ p unitMeasure, g + h = f ∧
      mass g = mass f / 2 ∧ mass h = mass f / 2 := by
  have hint : IntegrableOn (fun x ↦ ‖f x‖ ^ p.toReal) (Icc (0 : ℝ) 1) volume :=
    (MeasureTheory.Lp.memLp f).integrable_norm_rpow hp.ne' hpt
  have hcont := intervalIntegral.continuousOn_primitive_Icc hint
  have h0 : (∫ x in Icc (0 : ℝ) 0, ‖f x‖ ^ p.toReal) = 0 := by simp
  have h1 : (∫ x in Icc (0 : ℝ) 1, ‖f x‖ ^ p.toReal) = mass f :=
    (mass_eq_integral hp hpt f).symm
  have hn : 0 ≤ mass f := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hm : mass f / 2 ∈ Icc (∫ x in Icc (0 : ℝ) 0, ‖f x‖ ^ p.toReal)
      (∫ x in Icc (0 : ℝ) 1, ‖f x‖ ^ p.toReal) := by rw [h0, h1]; constructor <;> linarith
  obtain ⟨s, hs, hmass⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hm
  let A := Icc (0 : ℝ) s
  have hA : MeasurableSet A := measurableSet_Icc
  have hsub : A ∩ Icc (0 : ℝ) 1 = A := inter_eq_left.mpr (fun x hx ↦ ⟨hx.1, hx.2.trans hs.2⟩)
  have hg : mass (cut f A hA) = mass f / 2 := by
    rw [mass_cut hp hpt]
    change (∫ x, ‖f x‖ ^ p.toReal ∂((volume.restrict (Icc (0 : ℝ) 1)).restrict A)) = _
    rw [MeasureTheory.Measure.restrict_restrict hA, hsub]
    exact hmass
  refine ⟨cut f A hA, cut f Aᶜ hA.compl, cut_add_compl f A hA, hg, ?_⟩
  have h := mass_cut_add_compl hp hpt f A hA
  linarith

end ANNS.Lp
