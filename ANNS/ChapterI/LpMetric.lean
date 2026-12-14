module

public import ANNS.Foundations
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # ANNS I.6.27(i–ii), I.6.28: the Lᵖ distance on almost-everywhere classes

For `0 < p ≤ 1`, the additive-group norm used to construct the metric is
`‖f‖ₚ ^ p`. This does not assert scalar homogeneity of degree one. The ordinary
mathlib `Lp` quasi-norm is preserved; `metric` is an explicit metric structure
instead of a competing global instance. For `p ≥ 1` it is the usual Lᵖ metric.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ANNS.Lp

variable {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X} {p : ℝ≥0∞}

/-- The integral of the p-th power, expressed through the existing Lᵖ quasi-norm. -/
noncomputable def mass (f : MeasureTheory.Lp ℂ p μ) : ℝ := ‖f‖ ^ p.toReal

/-- The p-th-power integral scales with degree p. -/
theorem mass_smul (c : ℂ) (f : MeasureTheory.Lp ℂ p μ) :
    mass (c • f) = ‖c‖ ^ p.toReal * mass f := by
  simp only [mass, MeasureTheory.Lp.norm_def,
    eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_smul c f), eLpNorm_const_smul,
    ENNReal.toReal_mul, toReal_eNorm,
    Real.mul_rpow (norm_nonneg c) ENNReal.toReal_nonneg]

/-- The mass also equals the finite inhomogeneous extended Lᵖ norm. -/
theorem mass_eq_inhmg (hp : 0 < p) (hp1 : p ≤ 1) (f : MeasureTheory.Lp ℂ p μ) :
    mass f = (inhmgELpNorm f p μ).toReal := by
  rw [inhmgELpNorm_eq_eLpNorm_pow hp1 hp.ne', ← ENNReal.toReal_rpow]
  rfl

/-- Subadditivity for all `0 < p ≤ 1`; this is the key to the distance in I.6.27(i). -/
theorem mass_add_le (hp : 0 < p) (hp1 : p ≤ 1) (f g : MeasureTheory.Lp ℂ p μ) :
    mass (f + g) ≤ mass f + mass g := by
  have hf : inhmgELpNorm f p μ ≠ ∞ := by
    rw [inhmgELpNorm_eq_eLpNorm_pow hp1 hp.ne']
    exact (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (MeasureTheory.Lp.eLpNorm_ne_top f)).ne
  have hg : inhmgELpNorm g p μ ≠ ∞ := by
    rw [inhmgELpNorm_eq_eLpNorm_pow hp1 hp.ne']
    exact (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (MeasureTheory.Lp.eLpNorm_ne_top g)).ne
  rw [mass_eq_inhmg hp hp1, mass_eq_inhmg hp hp1, mass_eq_inhmg hp hp1,
    ← ENNReal.toReal_add hf hg]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩)
  rw [inhmgELpNorm_eq_eLpNorm_pow hp1 hp.ne',
    eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_add f g), ← inhmgELpNorm_eq_eLpNorm_pow hp1 hp.ne']
  exact inhmgELpNorm_add_le

/-- A genuine additive-group norm; its scalar degree is p, not one. -/
noncomputable def massAddGroupNorm (hp : 0 < p) (hp1 : p ≤ 1) :
    AddGroupNorm (MeasureTheory.Lp ℂ p μ) where
  toFun := mass
  map_zero' := by
    rw [mass, MeasureTheory.Lp.norm_zero, Real.zero_rpow]
    exact (ENNReal.toReal_pos hp.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)).ne'
  neg' f := by simp only [mass, MeasureTheory.Lp.norm_neg]
  add_le' := mass_add_le hp hp1
  eq_zero_of_map_eq_zero' f hf := by
    apply (MeasureTheory.Lp.norm_eq_zero_iff hp).mp
    have hn : 0 ≤ ‖f‖ := ENNReal.toReal_nonneg
    exact ((Real.rpow_eq_zero_iff_of_nonneg hn).mp hf).1

/-- The actual metric on Lᵖ for `0 < p ≤ 1`. It leaves the ordinary Lᵖ quasi-norm unchanged. -/
@[instance_reducible]
noncomputable def smallMetric (hp : 0 < p) (hp1 : p ≤ 1) :
    MetricSpace (MeasureTheory.Lp ℂ p μ) :=
  (massAddGroupNorm (μ := μ) hp hp1).toNormedAddCommGroup.toMetricSpace

/-- Formula for the small-exponent metric. -/
theorem smallMetric_dist (hp : 0 < p) (hp1 : p ≤ 1) (f g : MeasureTheory.Lp ℂ p μ) :
    (smallMetric hp hp1).dist f g = ‖f - g‖ ^ p.toReal := by
  change ‖-f + g‖ ^ p.toReal = _
  rw [show -f + g = -(f - g) by abel, MeasureTheory.Lp.norm_neg]

/-- ANNS's piecewise distance, implemented as a metric structure for every positive exponent. -/
@[instance_reducible]
noncomputable def metric (hp : 0 < p) : MetricSpace (MeasureTheory.Lp ℂ p μ) :=
  if h : 1 ≤ p then
    let : Fact (1 ≤ p) := ⟨h⟩
    inferInstance
  else smallMetric hp (le_of_not_ge h)

/-- The metric has exactly the distance specified in I.6.27. -/
theorem metric_dist (hp : 0 < p) (f g : MeasureTheory.Lp ℂ p μ) :
    (metric hp).dist f g = if 1 ≤ p then ‖f - g‖ else ‖f - g‖ ^ p.toReal := by
  by_cases h : 1 ≤ p
  · let : Fact (1 ≤ p) := ⟨h⟩
    have he : metric (μ := μ) hp = (inferInstance : MetricSpace (MeasureTheory.Lp ℂ p μ)) := by
      unfold metric
      rw [dite_eq_left h]
    rw [ite_eq_left h]
    exact (congrArg (fun m : MetricSpace (MeasureTheory.Lp ℂ p μ) ↦ m.dist f g) he).trans
      (dist_eq_norm f g)
  · have he : metric (μ := μ) hp = smallMetric hp (le_of_not_ge h) := by
      unfold metric
      rw [dite_eq_right h]
    rw [ite_eq_right h]
    exact (congrArg (fun m : MetricSpace (MeasureTheory.Lp ℂ p μ) ↦ m.dist f g) he).trans
      (smallMetric_dist hp (le_of_not_ge h) f g)

/-- Translation invariance, in both ranges of exponents. -/
theorem metric_add_right (hp : 0 < p) (f g a : MeasureTheory.Lp ℂ p μ) :
    (metric hp).dist (f + a) (g + a) = (metric hp).dist f g := by
  simp only [metric_dist, add_sub_add_right_eq_sub]

end ANNS.Lp

namespace ANNS.ChapterI

variable {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}

/-- I.6.27(i): the specified distance defines an actual metric on equivalence classes.
This applies in particular to Lebesgue measure on the unit interval. -/
@[instance_reducible]
noncomputable def mini_6_27_i {p : ℝ≥0∞} (hp : 0 < p) :
    MetricSpace (MeasureTheory.Lp ℂ p μ) := Lp.metric hp

/-- I.6.27(ii): all norm axioms for `p ≥ 1`. -/
theorem mini_6_27_ii {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (∀ f : MeasureTheory.Lp ℂ p μ, 0 ≤ ‖f‖) ∧
    (∀ f : MeasureTheory.Lp ℂ p μ, ‖f‖ = 0 ↔ f = 0) ∧
    (∀ (c : ℂ) (f : MeasureTheory.Lp ℂ p μ), ‖c • f‖ = ‖c‖ * ‖f‖) ∧
    (∀ f g : MeasureTheory.Lp ℂ p μ, ‖f + g‖ ≤ ‖f‖ + ‖g‖) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  exact ⟨norm_nonneg, fun _ ↦ norm_eq_zero, norm_smul, norm_add_le⟩

/-- I.6.28: equality is precisely almost-everywhere equality of representatives. -/
theorem remark_6_28 {p : ℝ≥0∞} (f g : MeasureTheory.Lp ℂ p μ) :
    f = g ↔ f =ᵐ[μ] g := MeasureTheory.Lp.ext_iff

end ANNS.ChapterI
