module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import ANNS.Riemann.DiscAtlas
public import ANNS.Riemann.AnalyticLevels

@[expose] public section
noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace ANNS.Riemann

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- A smooth change of complex coordinates in one complex dimension is holomorphic. -/
theorem analytic_coord [IsManifold 𝓘(ℂ) ∞ Y]
    {D E : OpenPartialHomeomorph Y ℂ} (hd : D ∈ atlas ℂ Y)
    (he : E ∈ atlas ℂ Y) {z : ℂ} (hz : z ∈ D.target) (he' : D.symm z ∈ E.source) :
    AnalyticAt ℂ (fun w => E (D.symm w)) z := by
  have hc : ContDiffOn ℂ ∞ (D.symm ≫ₕ E) (D.symm ≫ₕ E).source := by
    intro w hw
    exact ((contDiffGroupoid ∞ 𝓘(ℂ)).compatible hd he).1 w
      ⟨hw, Set.mem_range_self w⟩ |>.mono (fun x hx => ⟨hx, Set.mem_range_self x⟩)
  exact (hc.differentiableOn (by simp)).analyticAt
    ((D.symm ≫ₕ E).open_source.mem_nhds (show z ∈ (D.symm ≫ₕ E).source from ⟨hz,he'⟩))

theorem analytic_circle (c : ℂ) (r t : ℝ) : AnalyticAt ℝ (circleMap c r) t := by
  have a : AnalyticAt ℝ (fun x : ℝ => (x : ℂ) * Complex.I) t :=
    (Complex.ofRealCLM.analyticAt t).mul analyticAt_const
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_cexp.restrictScalars.comp a))

theorem circle_point {c z : ℂ} {r : ℝ} (h : z ∈ sphere c r) :
    ∃ t ∈ Icc (-Real.pi) Real.pi, circleMap c r t = z := by
  refine ⟨(z-c).arg, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
  rw [mem_sphere, dist_eq_norm] at h
  rw [← h, circleMap, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]

namespace DiscChart

variable (D : DiscChart Y) {r : ℝ}

def traceCircle (r t : ℝ) : Y := D.chart.symm (circleMap D.center r t)

theorem trace_mem (hr : 0 < r) (t : ℝ) : D.traceCircle r t ∈ D.circle r :=
  ⟨_, circleMap_mem_sphere D.center hr.le t, rfl⟩

theorem continuous_trace (hr : 0 < r) (h : r ≤ 2 * D.radius) :
    Continuous (D.traceCircle r) :=
  D.chart.symm.continuousOn.comp_continuous
    (show Continuous (circleMap D.center r) from
      continuous_iff_continuousAt.mpr fun t => (analytic_circle D.center r t).continuousAt)
    (fun t => D.sphere_subset_target h (circleMap_mem_sphere D.center hr.le t))

theorem parametrize {y : Y} (hy : y ∈ D.circle r) :
    ∃ t ∈ Icc (-Real.pi) Real.pi, D.traceCircle r t = y := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨t, ht, htz⟩ := circle_point hz
  exact ⟨t, ht, congrArg D.chart.symm htz⟩

variable (E : DiscChart Y)

/-- Parameters where the circle of D lies in the reserved closed disc of E. -/
def angles (r : ℝ) : Set ℝ :=
  Icc (-Real.pi) Real.pi ∩ D.traceCircle r ⁻¹' E.closedDisc (2 * E.radius)

theorem compact_angles [T2Space Y] (hr : 0 < r) (h : r ≤ 2 * D.radius) :
    IsCompact (D.angles E r) :=
  isCompact_Icc.inter_right ((E.isCompact_closedDisc le_rfl).isClosed.preimage
    (D.continuous_trace hr h))

def inChart (r t : ℝ) := E.chart (D.traceCircle r t)

/-- Squared distance avoids a singularity at the other centre. -/
def level (r t : ℝ) : ℝ := Complex.normSq (D.inChart E r t - E.center)

theorem analytic_inChart [IsManifold 𝓘(ℂ) ∞ Y] (hr : 0 < r) (h : r ≤ 2 * D.radius)
    {t : ℝ} (ht : D.traceCircle r t ∈ E.chart.source) :
    AnalyticAt ℝ (D.inChart E r) t :=
  (analytic_coord D.mem_atlas E.mem_atlas
    (D.sphere_subset_target h (circleMap_mem_sphere D.center hr.le t)) ht).restrictScalars.comp
      (analytic_circle D.center r t)

theorem analytic_level [IsManifold 𝓘(ℂ) ∞ Y] (hr : 0 < r) (h : r ≤ 2 * D.radius) :
    AnalyticOnNhd ℝ (D.level E r) (D.angles E r) := by
  intro t ht
  have a := (D.analytic_inChart E hr h (E.closedDisc_subset_source le_rfl ht.2)).sub
    (analyticAt_const (v := E.center))
  have b := (Complex.reCLM.analyticAt _).comp a
  have c := (Complex.imCLM.analyticAt _).comp a
  exact (b.mul b).add (c.mul c)

/-- At a crossing the second squared radius changes with nonzero speed
in the angle parameter of the first circle. -/
def RegularCrossing (D : DiscChart Y) (r : ℝ) (E : DiscChart Y) (s : ℝ) : Prop :=
  ∀ t ∈ Icc (-Real.pi) Real.pi, D.traceCircle r t ∈ E.circle s →
    deriv (D.level E r) t ≠ 0

theorem angle_level {s t : ℝ} (hs : s ≤ 2 * E.radius) (ht : t ∈ Icc (-Real.pi) Real.pi)
    (hx : D.traceCircle r t ∈ E.circle s) :
    t ∈ D.angles E r ∧ D.level E r t = s ^ 2 := by
  have h' := (E.mem_circle hs).mp hx
  refine ⟨⟨ht, (E.mem_closedDisc le_rfl).mpr ⟨h'.1, h'.2.le.trans hs⟩⟩, ?_⟩
  rw [level, Complex.normSq_eq_norm_sq, ← dist_eq_norm, inChart, h'.2]

theorem finite_bad_radii [T2Space Y] [IsManifold 𝓘(ℂ) ∞ Y]
    (D : DiscChart Y) (r : ℝ) (hr : 0 < r) (h : r ≤ 2 * D.radius) (E : DiscChart Y) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ s ∈ Ioo E.radius (2 * E.radius), s ∉ bad →
      (D.circle r ∩ E.circle s).Finite ∧ RegularCrossing D r E s := by
  obtain ⟨bad, hb, hreg⟩ := exists_finite_exceptional_levels
    (D.compact_angles E hr h) (D.analytic_level E hr h)
  refine ⟨Real.sqrt '' bad, hb.image _, ?_⟩
  intro s hs hgood
  have hs' := hs.2.le
  have hsq : s ^ 2 ∉ bad :=
    fun hbad => hgood ⟨_, hbad, Real.sqrt_sq (E.radius_pos.trans hs.1).le⟩
  obtain ⟨hf, hd⟩ := hreg _ hsq
  constructor
  · apply (hf.image (D.traceCircle r)).subset
    rintro x ⟨hx, hx'⟩
    obtain ⟨t, ht, rfl⟩ := D.parametrize hx
    exact ⟨t, D.angle_level E hs' ht hx', rfl⟩
  · intro t ht hx
    exact hd t (D.angle_level E hs' ht hx).1 (D.angle_level E hs' ht hx).2

end DiscChart
end ANNS.Riemann
