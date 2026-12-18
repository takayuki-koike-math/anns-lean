module

public import ANNS.Riemann.CircleIntersections
public import ANNS.Riemann.ChooseRadii

/-!
# Simultaneous general position of the boundary circles and a slicing direction

There is no need for a global holomorphic function. In each coordinate disc an
independent real shear suffices to decompose all visible circle arcs into graphs.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace ANNS.Riemann

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem exists_regular_boundary_family [T2Space Y] [IsManifold 𝓘(ℂ) ∞ Y]
    (A : DiscAtlas Y) (P : Set Y) (hP : P.Finite) :
    ∃ s, RegularBoundaryFamily A s P DiscChart.RegularCrossing :=
  choose_regular_radii A P hP DiscChart.RegularCrossing DiscChart.finite_bad_radii

/-- A shear of the real coordinate keeps the second coordinate unchanged. -/
def abscissa (k : ℝ) (z : ℂ) : ℝ := z.re + k * z.im

def shear (k : ℝ) : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (abscissa k z, z.im)
  invFun p := ⟨p.1 - k * p.2, p.2⟩
  left_inv := by intro z; apply Complex.ext <;> simp [abscissa]
  right_inv := by intro p; ext <;> simp [abscissa]
  continuous_toFun := by unfold abscissa; fun_prop
  continuous_invFun := by
    have h : (fun p : ℝ × ℝ => (⟨p.1 - k * p.2, p.2⟩ : ℂ)) =
        fun p => ((p.1 - k * p.2 : ℝ) : ℂ) + p.2 * Complex.I := by
      funext p
      apply Complex.ext <;> simp
    rw [h]
    fun_prop

theorem analytic_abscissa (k : ℝ) {g : ℝ → ℂ} {t : ℝ} (h : AnalyticAt ℝ g t) :
    AnalyticAt ℝ (abscissa k ∘ g) t :=
  ((Complex.reCLM.analyticAt _).comp h).add
    (analyticAt_const.mul ((Complex.imCLM.analyticAt _).comp h))

/-- The exceptional shear parameters on a compact piece of a regular arc. -/
def badSlopes (g : ℝ → ℂ) (S : Set ℝ) : Set ℝ :=
  {k | ∃ t ∈ S, ∀ᶠ u in 𝓝 t, abscissa k (g u) = abscissa k (g t)}

theorem finite_badSlopes {g : ℝ → ℂ} {S : Set ℝ} (hs : IsCompact S)
    (ha : AnalyticOnNhd ℝ g S) (hvar : ∀ t ∈ S, ¬ ∀ᶠ u in 𝓝 t, g u = g t) :
    (badSlopes g S).Finite := by
  refine hs.induction_on (p := fun T => (badSlopes g T).Finite) ?_ ?_ ?_ ?_
  · simp [badSlopes]
  · intro T U htu hu
    apply hu.subset
    rintro k ⟨t, ht, h⟩
    exact ⟨t, htu ht, h⟩
  · intro T U hT hU
    apply (hT.union hU).subset
    rintro k ⟨t, ht, h⟩
    exact ht.elim (fun h' => .inl ⟨t,h',h⟩) (fun h' => .inr ⟨t,h',h⟩)
  intro x hx
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (ha x hx).eventually_analyticAt
  refine ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), ?_⟩
  have hc (k : ℝ) (hk : k ∈ badSlopes g (ball x r)) :
      ∀ᶠ y in 𝓝 x, abscissa k (g y) = abscissa k (g x) := by
    obtain ⟨t, ht, h⟩ := hk
    have hp : AnalyticOnNhd ℝ (abscissa k ∘ g) (ball x r) :=
      fun z hz => analytic_abscissa k (hr' hz)
    have he := hp.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := abscissa k (g t))) (convex_ball x r).isPreconnected ht h
    filter_upwards [ball_mem_nhds x hr] with y hy
    exact (he hy).trans (he (mem_ball_self hr)).symm
  apply Set.Subsingleton.finite
  intro k hk l hl
  by_contra hne
  apply hvar x hx
  filter_upwards [hc k hk, hc l hl] with y hy hy'
  unfold abscissa at hy hy'
  have hi : (g y).im = (g x).im := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (k-l)*((g y).im-(g x).im) = 0 by
      linear_combination hy - hy')).resolve_left (sub_ne_zero.mpr hne)
  rw [hi] at hy
  exact Complex.ext (add_right_cancel hy) hi

namespace DiscChart

variable (D E : DiscChart Y) {r : ℝ}

/-- Injectivity on a half-open turn handles the repeated endpoint exactly. -/
theorem injOn_trace (hr : 0 < r) (h : r ≤ 2 * D.radius) :
    InjOn (D.traceCircle r) (Ioc (-Real.pi) Real.pi) := by
  have hπ := Real.pi_pos
  have hinj : InjOn (circleMap D.center r) (Ioc (-Real.pi) Real.pi) := by
    rw [← uIoc_of_le (show -Real.pi ≤ Real.pi by linarith)]
    exact injOn_circleMap_of_abs_sub_le hr.ne' (by rw [abs_le]; constructor <;> linarith)
  intro x hx y hy he
  exact hinj hx hy (D.chart.symm.injOn (D.sphere_subset_target h
    (circleMap_mem_sphere D.center hr.le x)) (D.sphere_subset_target h
      (circleMap_mem_sphere D.center hr.le y)) he)

theorem finite_marked_angles (hr : 0 < r) (h : r ≤ 2 * D.radius)
    {P : Set Y} (hp : P.Finite) :
    {t ∈ Icc (-Real.pi) Real.pi | D.traceCircle r t ∈ P}.Finite := by
  let W := Ioc (-Real.pi) Real.pi ∩ D.traceCircle r ⁻¹' P
  have hw : W.Finite :=
    (hp.subset (show D.traceCircle r '' W ⊆ P from image_subset_iff.mpr inter_subset_right)).of_finite_image
      ((D.injOn_trace hr h).mono inter_subset_left)
  apply (hw.insert (-Real.pi)).subset
  rintro t ⟨⟨h1,h2⟩,hp'⟩
  exact h1.eq_or_lt.elim (fun e => Or.inl e.symm) (fun e => Or.inr ⟨⟨e,h2⟩,hp'⟩)

theorem inChart_varies (hr : 0 < r) (h : r ≤ 2 * D.radius)
    {t : ℝ} (ht : D.traceCircle r t ∈ E.chart.source) :
    ¬ ∀ᶠ u in 𝓝 t, D.inChart E r u = D.inChart E r t := by
  intro he
  have hconst : circleMap D.center r =ᶠ[𝓝 t] (fun _ => circleMap D.center r t) := by
    filter_upwards [(D.continuous_trace hr h).continuousAt.preimage_mem_nhds
      (E.chart.open_source.mem_nhds ht), he] with u hu heq
    exact D.chart.symm.injOn (D.sphere_subset_target h (circleMap_mem_sphere _ hr.le _))
      (D.sphere_subset_target h (circleMap_mem_sphere _ hr.le _))
      (E.chart.injOn hu ht heq)
  have hd := hconst.deriv_eq
  rw [deriv_circleMap, deriv_const] at hd
  have hn := circleMap_mem_sphere 0 hr.le t
  rw [mem_sphere, dist_zero_right] at hn
  exact (mul_ne_zero (norm_pos_iff.mp (hn.symm ▸ hr)) Complex.I_ne_zero) hd

def GoodSlope (D : DiscChart Y) (r : ℝ) (E : DiscChart Y) (k : ℝ) : Prop :=
  k ∉ badSlopes (D.inChart E r) (D.angles E r)

theorem analytic_inChart_angles [IsManifold 𝓘(ℂ) ∞ Y] (hr : 0 < r) (h : r ≤ 2 * D.radius) :
    AnalyticOnNhd ℝ (D.inChart E r) (D.angles E r) :=
  fun _ ht => D.analytic_inChart E hr h (E.closedDisc_subset_source le_rfl ht.2)

theorem finite_bad_directions [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]
    (hr : 0 < r) (h : r ≤ 2 * D.radius) :
    (badSlopes (D.inChart E r) (D.angles E r)).Finite :=
  finite_badSlopes (D.compact_angles E hr h) (D.analytic_inChart_angles E hr h)
    (fun _ ht => D.inChart_varies E hr h (E.closedDisc_subset_source le_rfl ht.2))

theorem finite_slice [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]
    (hr : 0 < r) (h : r ≤ 2 * D.radius) {k : ℝ} (hk : GoodSlope D r E k) (c : ℝ) :
    {t ∈ D.angles E r | abscissa k (D.inChart E r t) = c}.Finite := by
  apply finite_level_of_not_eventually_eq (f := abscissa k ∘ D.inChart E r)
    (D.compact_angles E hr h) (fun t ht =>
      analytic_abscissa k (D.analytic_inChart_angles E hr h t ht))
  intro t ht hconst
  exact hk ⟨t, ht, hconst.mono fun _ he => he.trans hconst.self_of_nhds.symm⟩

theorem finite_turns [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]
    (hr : 0 < r) (h : r ≤ 2 * D.radius) {k : ℝ} (hk : GoodSlope D r E k) :
    {t ∈ D.angles E r | deriv (abscissa k ∘ D.inChart E r) t = 0}.Finite :=
  finite_critical_points_of_not_locally_constant (D.compact_angles E hr h)
    (fun t ht => analytic_abscissa k (D.analytic_inChart_angles E hr h t ht))
    (fun t ht hconst => hk ⟨t, ht, hconst⟩)

end DiscChart

theorem DiscAtlas.exists_common_direction [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]
    (A : DiscAtlas Y) {s : Fin A.size → ℝ} (hs : A.Admissible s) (E : DiscChart Y) :
    ∃ k : ℝ, ∀ i, DiscChart.GoodSlope (A.patch i) (s i) E k := by
  have h := Set.finite_iUnion (fun i => (A.patch i).finite_bad_directions E
    (A.radius_pos hs i) (hs i).2)
  obtain ⟨k, hk⟩ := h.exists_notMem
  exact ⟨k, fun i h' => hk (mem_iUnion.mpr ⟨i, h'⟩)⟩

end ANNS.Riemann
