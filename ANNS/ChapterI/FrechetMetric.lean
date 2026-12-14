module

public import ANNS.ChapterI.TVSBoundedness
public import ANNS.Foundations
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # The explicit bounded series distance in ANNS I.6.42

The distance is the source's sum of `2⁻ʲ pⱼ(x-y)/(1+pⱼ(x-y))`.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function Topology
open scoped Topology

namespace ANNS.Frechet

def gauge (r : ℝ) : ℝ := r / (1 + r)

theorem gauge_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ gauge r :=
  div_nonneg hr (by linarith)

theorem gauge_le_one {r : ℝ} (hr : 0 ≤ r) : gauge r ≤ 1 := by
  rw [gauge, div_le_one (by linarith : 0 < 1 + r)]
  linarith

theorem gauge_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : gauge a ≤ gauge b := by
  rw [gauge, gauge, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem gauge_lt_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : gauge a < gauge b ↔ a < b := by
  rw [gauge, gauge, div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem gauge_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gauge (a + b) ≤ gauge a + gauge b := by
  unfold gauge
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left ha (by linarith) (by linarith))
    (div_le_div_of_nonneg_left hb (by linarith) (by linarith))

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def distanceTerm (p : ℕ → Seminorm ℂ E) (x y : E) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ j * gauge (p j (x - y))

theorem distanceTerm_nonneg (p : ℕ → Seminorm ℂ E) (x y : E) (j : ℕ) :
    0 ≤ distanceTerm p x y j := mul_nonneg (by positivity) (gauge_nonneg (apply_nonneg _ _))

theorem distanceTerm_le (p : ℕ → Seminorm ℂ E) (x y : E) (j : ℕ) :
    distanceTerm p x y j ≤ (1 / 2 : ℝ) ^ j :=
  mul_le_of_le_one_right (by positivity) (gauge_le_one (apply_nonneg _ _))

theorem summable_distanceTerm (p : ℕ → Seminorm ℂ E) (x y : E) :
    Summable (distanceTerm p x y) :=
  Summable.of_nonneg_of_le (distanceTerm_nonneg p x y) (distanceTerm_le p x y)
    (summable_geometric_of_norm_lt_one (by norm_num))

def seriesDistance (p : ℕ → Seminorm ℂ E) (x y : E) : ℝ := ∑' j, distanceTerm p x y j

theorem seriesDistance_nonneg (p : ℕ → Seminorm ℂ E) (x y : E) :
    0 ≤ seriesDistance p x y := tsum_nonneg (distanceTerm_nonneg p x y)

theorem seriesDistance_le_two (p : ℕ → Seminorm ℂ E) (x y : E) :
    seriesDistance p x y ≤ 2 := by
  calc
    _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
      (summable_distanceTerm p x y).tsum_le_tsum (distanceTerm_le p x y)
        (summable_geometric_of_norm_lt_one (by norm_num))
    _ = 2 := by rw [tsum_geometric_of_norm_lt_one (by norm_num)]; norm_num

theorem distanceTerm_le_seriesDistance (p : ℕ → Seminorm ℂ E) (x y : E) (j : ℕ) :
    distanceTerm p x y j ≤ seriesDistance p x y :=
  (summable_distanceTerm p x y).le_tsum j (fun i _ ↦ distanceTerm_nonneg p x y i)

@[simp] theorem seriesDistance_self (p : ℕ → Seminorm ℂ E) (x : E) :
    seriesDistance p x x = 0 := by simp [seriesDistance, distanceTerm, gauge]

theorem seriesDistance_comm (p : ℕ → Seminorm ℂ E) (x y : E) :
    seriesDistance p x y = seriesDistance p y x := by
  unfold seriesDistance
  apply tsum_congr
  intro j
  rw [distanceTerm, distanceTerm, map_sub_rev]

theorem seriesDistance_triangle (p : ℕ → Seminorm ℂ E) (x y z : E) :
    seriesDistance p x z ≤ seriesDistance p x y + seriesDistance p y z := by
  simp only [seriesDistance]
  rw [← (summable_distanceTerm p x y).tsum_add
    (summable_distanceTerm p y z)]
  apply (summable_distanceTerm p x z).tsum_le_tsum _
    ((summable_distanceTerm p x y).add (summable_distanceTerm p y z))
  intro j
  have htri : p j (x - z) ≤ p j (x - y) + p j (y - z) := by
    simpa only [sub_add_sub_cancel] using map_add_le_add (p j) (x - y) (y - z)
  have h := (gauge_mono (apply_nonneg _ _) htri).trans
    (gauge_add_le (apply_nonneg _ _) (apply_nonneg _ _))
  simpa only [distanceTerm, mul_add] using mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ j)

theorem seriesDistance_translate (p : ℕ → Seminorm ℂ E) (x y a : E) :
    seriesDistance p (x + a) (y + a) = seriesDistance p x y := by
  simp only [seriesDistance, distanceTerm, add_sub_add_right_eq_sub]

theorem seminorm_lt_of_seriesDistance_lt (p : ℕ → Seminorm ℂ E) (x y : E)
    (j : ℕ) {r : ℝ} (hr : 0 < r)
    (h : seriesDistance p x y < (1 / 2 : ℝ) ^ j * gauge r) : p j (x - y) < r := by
  have hh := (distanceTerm_le_seriesDistance p x y j).trans_lt h
  exact (gauge_lt_iff (apply_nonneg _ _) hr.le).mp
    ((mul_lt_mul_iff_right₀ (by positivity : 0 < (1 / 2 : ℝ) ^ j)).mp hh)

/-- A separate copy carries the explicit distance, without overwriting a user's topology. -/
@[nolint unusedArguments]
def MetricModel (_p : ℕ → Seminorm ℂ E) := E

instance (p : ℕ → Seminorm ℂ E) : AddCommGroup (MetricModel p) := inferInstanceAs (AddCommGroup E)
instance (p : ℕ → Seminorm ℂ E) : Module ℂ (MetricModel p) := inferInstanceAs (Module ℂ E)
instance (p : ℕ → Seminorm ℂ E) : PseudoMetricSpace (MetricModel p) where
  dist := seriesDistance p
  dist_self := seriesDistance_self p
  dist_comm := seriesDistance_comm p
  dist_triangle := seriesDistance_triangle p

instance (p : ℕ → Seminorm ℂ E) : IsTopologicalAddGroup (MetricModel p) where
  continuous_add := by
    have hl : LipschitzWith 2 (fun z : MetricModel p × MetricModel p ↦ z.1 + z.2) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hh := seriesDistance_triangle p (x.1 + x.2) (y.1 + x.2) (y.1 + y.2)
      rw [seriesDistance_translate] at hh
      have hs : seriesDistance p (y.1 + x.2) (y.1 + y.2) = seriesDistance p x.2 y.2 := by
        simpa only [add_comm] using seriesDistance_translate p x.2 y.2 y.1
      rw [hs] at hh
      change seriesDistance p (x.1 + x.2) (y.1 + y.2) ≤ 2 * dist x y
      rw [Prod.dist_eq]
      apply hh.trans
      change _ ≤ 2 * max (seriesDistance p x.1 y.1) (seriesDistance p x.2 y.2)
      linarith [le_max_left (seriesDistance p x.1 y.1) (seriesDistance p x.2 y.2),
        le_max_right (seriesDistance p x.1 y.1) (seriesDistance p x.2 y.2)]
    exact hl.continuous
  continuous_neg := by
    have hi : Isometry (fun x : MetricModel p ↦ -x) := by
      apply isometry_iff_dist_eq.mpr
      intro x y
      change seriesDistance p (-x) (-y) = seriesDistance p x y
      simp only [seriesDistance, distanceTerm, neg_sub_neg, map_sub_rev]
    exact hi.continuous

theorem continuous_model_seminorm (p : ℕ → Seminorm ℂ E) (j : ℕ) :
    Continuous (fun x : MetricModel p ↦ p j x) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.continuousAt_iff.mpr
  intro r hr
  refine ⟨(1 / 2 : ℝ) ^ j * gauge r, by unfold gauge; positivity, ?_⟩
  intro y hy
  have hsmall := seminorm_lt_of_seriesDistance_lt p y x j hr hy
  have h1 : p j y ≤ p j (y - x) + p j x := by
    calc
      _ = p j ((y - x) + x) := by rw [sub_add_cancel]
      _ ≤ _ := map_add_le_add (p j) _ _
  have h2 : p j x ≤ p j (y - x) + p j y := by
    calc
      _ = p j ((x - y) + y) := by rw [sub_add_cancel]
      _ ≤ p j (x - y) + p j y := map_add_le_add (p j) _ _
      _ = _ := by rw [map_sub_rev (p j)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem continuous_seriesDistance [TopologicalSpace E] {p : ℕ → Seminorm ℂ E}
    (hp : WithSeminorms p) (x : E) : Continuous (fun y ↦ seriesDistance p y x) := by
  let : IsTopologicalAddGroup E := hp.isTopologicalAddGroup
  apply continuous_tsum (u := fun j : ℕ ↦ (1 / 2 : ℝ) ^ j)
  · intro j
    have h : Continuous (fun y ↦ p j (y - x)) :=
      (hp.continuous_seminorm j).comp (continuous_id.sub continuous_const)
    exact continuous_const.mul (h.div (continuous_const.add h)
      (fun y ↦ ne_of_gt (by positivity)))
  · exact summable_geometric_of_norm_lt_one (by norm_num)
  · intro j y
    rw [Real.norm_eq_abs, abs_of_nonneg (distanceTerm_nonneg p y x j)]
    exact distanceTerm_le p y x j

/-- I.6.42(i): the exact series distance induces the original seminorm topology. -/
def seriesHomeomorph [TopologicalSpace E] {p : ℕ → Seminorm ℂ E}
    (hp : WithSeminorms p) : E ≃ₜ MetricModel p where
  toEquiv := Equiv.refl E
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    change Tendsto (fun y : E ↦ seriesDistance p y x) (𝓝 x) (𝓝 0)
    simpa only [seriesDistance_self] using
      (continuous_seriesDistance hp x).continuousAt.tendsto (x := x)
  continuous_invFun := hp.continuous_of_continuous_comp
    (show MetricModel p →ₗ[ℂ] E from LinearMap.id) (continuous_model_seminorm p)

/-- The separating condition makes the explicit series pseudometric a genuine metric. -/
theorem seriesDistance_eq_zero_iff [TopologicalSpace E] [T1Space E]
    {p : ℕ → Seminorm ℂ E} (hp : WithSeminorms p) (x y : E) :
    seriesDistance p x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hxy
    obtain ⟨j, hj⟩ := hp.separating_of_T1 (x - y) (sub_ne_zero.mpr hxy)
    have hpos : 0 < distanceTerm p x y j := by
      have : 0 < p j (x - y) := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hj)
      unfold distanceTerm gauge
      positivity
    have hb := distanceTerm_le_seriesDistance p x y j
    rw [h] at hb
    exact (not_lt_of_ge hb) hpos
  · rintro rfl
    exact seriesDistance_self p x

/-- The genuine source metric for a Hausdorff seminorm topology. -/
@[instance_reducible] def seriesMetric [TopologicalSpace E] [T1Space E] {p : ℕ → Seminorm ℂ E}
    (hp : WithSeminorms p) : MetricSpace (MetricModel p) where
  toPseudoMetricSpace := inferInstance
  eq_of_dist_eq_zero := fun h ↦ (seriesDistance_eq_zero_iff hp _ _).mp h

/-- The entire explicit metric model is metric bounded (diameter at most two). -/
theorem model_univ_bounded (p : ℕ → Seminorm ℂ E) :
    Bornology.IsBounded (univ : Set (MetricModel p)) := by
  rw [Metric.isBounded_iff]
  exact ⟨2, fun x _ y _ ↦ seriesDistance_le_two p x y⟩

/-- A nonzero Hausdorff seminormed TVS is never TVS bounded as a whole. -/
theorem not_tvs_bounded_univ [TopologicalSpace E] [T1Space E] [Nontrivial E]
    {p : ℕ → Seminorm ℂ E} (hp : WithSeminorms p) : ¬ TVS.Bounded (univ : Set E) := by
  intro hb
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨j, hj⟩ := hp.separating_of_T1 x hx
  obtain ⟨C, hC, hbound⟩ := (TVS.bounded_iff_seminorm_bounded hp univ).mp hb j
  have hpj : 0 < p j x := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hj)
  let t : ℝ := C / p j x + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hbad := hbound ((t : ℂ) • x) (mem_univ _)
  rw [map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hbad
  dsimp [t] at hbad
  have hc : C / p j x * p j x = C := div_mul_cancel₀ _ hpj.ne'
  nlinarith

end ANNS.Frechet
