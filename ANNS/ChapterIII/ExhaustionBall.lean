module

public import ANNS.ChapterIII.LeviScalar
public import ANNS.ChapterIII.StrictCorrection
public import ANNS.ChapterIII.StrictPull

/-! # ANNS III.2.152. Strictly plurisubharmonic logarithmic exhaustions of Euclidean balls -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1430000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Strict
open scoped Topology ContDiff
variable {n : ℕ} {r t c : ℝ}

/-- Logarithmic potential with an arbitrary additive normalisation. -/
def barrier (r a t : ℝ) : ℝ := a - Real.log (r - t)

theorem barrier_smooth (a : ℝ) (h : t < r) : ContDiffAt ℝ ∞ (barrier r a) t :=
  contDiffAt_const.sub ((contDiffAt_const.sub contDiffAt_id).log (sub_pos.mpr h).ne')

theorem barrier_first (a : ℝ) (h : t < r) :
    deriv (barrier r a) t = (r - t)⁻¹ := by
  have d : HasDerivAt (fun s : ℝ => r - s) (-1) t := (hasDerivAt_id' t).const_sub r
  change deriv (fun s => a - Real.log (r - s)) t = _
  simpa only [neg_div,neg_neg,one_div] using
    ((d.log (sub_pos.mpr h).ne').const_sub a).deriv

theorem barrier_second (a : ℝ) (h : t < r) :
    deriv (deriv (barrier r a)) t = 1 / (r - t)^2 := by
  have e : deriv (barrier r a) =ᶠ[𝓝 t] (fun s : ℝ => r - s)⁻¹ := by
    filter_upwards [gt_mem_nhds h] with s hs
    exact barrier_first a hs
  have d : HasDerivAt (fun s : ℝ => r - s) (-1) t := (hasDerivAt_id' t).const_sub r
  rw [e.deriv_eq,(d.inv (sub_pos.mpr h).ne').deriv,neg_neg]

theorem barrier_bound (a : ℝ) (h : t < r) :
    barrier r a t ≤ c ↔ t ≤ r - Real.exp (a - c) := by
  rw [le_sub_comm,← Real.le_log_iff_exp_le (sub_pos.mpr h)]
  unfold barrier
  exact sub_le_comm

theorem barrier_nonneg (h : t < r) (d : 0 ≤ t) :
    0 ≤ barrier r (Real.log r) t :=
  sub_nonneg.mpr (Real.log_le_log (sub_pos.mpr h) (sub_le_self _ d))

theorem barrier_zero (h : t < r) (d : 0 ≤ t) :
    barrier r (Real.log r) t = 0 ↔ t = 0 := by
  unfold barrier
  rw [sub_eq_zero,Real.log_injOn_pos.eq_iff (d.trans_lt h) (sub_pos.mpr h)]
  constructor <;> intro u <;> linarith

theorem radius (r : ℝ) (z : H n) (e : square z ≤ r) : ‖z‖ ≤ Real.sqrt r := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  have t : ‖z i‖^2 ≤ square z := Finset.single_le_sum (f := fun j => ‖z j‖^2)
    (fun _ _ => _root_.sq_nonneg _) (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le (t.trans e)

def distanceSq (p z : H n) : ℝ := square (z - p)
theorem difference_analytic (p z : H n) : AnalyticAt ℂ (fun w => w - p) z :=
  analyticAt_id.sub analyticAt_const
theorem difference_injective (p z : H n) :
    Function.Injective (fderiv ℂ (fun w => w - p) z) := by
  have h : HasFDerivAt (fun w : H n => w - p) (ContinuousLinearMap.id ℂ (H n)) z :=
    (hasFDerivAt_id z).sub_const p
  rw [h.fderiv]
  exact Function.injective_id

theorem compact_closed_ball (p : H n) (u : ℝ) (k : Continuous (distanceSq p)) :
    IsCompact {z | distanceSq p z ≤ u} := by
  apply (isCompact_closedBall p (Real.sqrt u)).of_isClosed_subset (isClosed_le k continuous_const)
  intro z hz
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact radius _ _ hz

def region (p : H n) (r : ℝ) : Set (H n) := {z | distanceSq p z < r}

theorem small_ball {p : H n} {Ω : Set (H n)} (o : IsOpen Ω) (i : p ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ region p r ⊆ Ω := by
  obtain ⟨δ,u,s⟩ := Metric.isOpen_iff.mp o p i
  refine ⟨(δ / 2)^2,pow_pos (half_pos u) 2,?_⟩
  intro z hz
  apply s
  rw [Metric.mem_ball,dist_eq_norm]
  have a := radius _ (z - p) (le_of_lt (show distanceSq p z < _ from hz))
  rw [Real.sqrt_sq (half_pos u).le] at a
  exact a.trans_lt (half_lt_self u)

def logarithmic (p : H n) (r a : ℝ) := barrier r a ∘ distanceSq p

theorem sublevel_ball (p : H n) (r a c : ℝ) :
    region p r ∩ {z | logarithmic p r a z ≤ c} =
      {z | distanceSq p z ≤ r - Real.exp (a - c)} := by
  ext z
  constructor
  · exact fun h => (barrier_bound a (show distanceSq p z < r from h.1)).mp h.2
  intro e
  have h : distanceSq p z < r := lt_of_le_of_lt e (sub_lt_self _ (Real.exp_pos _))
  exact ⟨h,(barrier_bound a h).mpr e⟩

variable {p z : H n} {a : ℝ}

theorem distance_smooth (p : H n) : ContDiff ℝ ∞ (distanceSq p) :=
  smooth_square.comp (contDiff_id.sub contDiff_const)

theorem distance_strict (p z : H n) :
    StrictAt (Plane.ofReal (distanceSq p)) z :=
  StrictAt.pull (F := fun w => w - p) (strict_square univ _ trivial)
    (difference_analytic p z) (difference_injective p z)

theorem distance_zero (p z : H n) : distanceSq p z = 0 ↔ z = p := by
  refine ⟨fun e => ?_,fun e => ?_⟩
  · by_contra h
    exact (FubiniStudy.sq_pos (sub_ne_zero.mpr h)).ne' e
  · rw [e,distanceSq,sub_self,square_zero]

theorem region_open (p : H n) (r : ℝ) : IsOpen (region p r) :=
  isOpen_lt (distance_smooth p).continuous continuous_const

theorem log_smooth (p : H n) (r a : ℝ) :
    ContDiffOn ℝ ∞ (logarithmic p r a) (region p r) :=
  fun z h => ((barrier_smooth a (show distanceSq p z < r from h)).comp z
    (distance_smooth p).contDiffAt).contDiffWithinAt

theorem log_strict (p : H n) (r a : ℝ) :
    StrictOn (region p r) (Plane.ofReal (logarithmic p r a)) := by
  intro z h
  have d : distanceSq p z < r := h
  exact Chain.scalar_strict ((distance_smooth p).contDiffAt.of_le (by simp))
    ((barrier_smooth a d).of_le (by simp)) (distance_strict p z)
    (by rw [barrier_first a d]; exact inv_pos.mpr (sub_pos.mpr d))
    (by rw [barrier_second a d]; exact div_nonneg zero_le_one (sq_nonneg _))

theorem log_compact (p : H n) (r a c : ℝ) :
    IsCompact (region p r ∩ {z | logarithmic p r a z ≤ c}) := by
  rw [sublevel_ball]
  exact compact_closed_ball _ _ (distance_smooth p).continuous

/-- In particular this gives the unnormalised function of III.2.152
    on the ball of radius R (take r = R², a = 0, p = 0). -/
theorem ball (p : H n) (r a : ℝ) :
    ContDiffOn ℝ ∞ (logarithmic p r a) (region p r) ∧
    StrictOn (region p r) (Plane.ofReal (logarithmic p r a)) ∧
    ∀ c, IsCompact (region p r ∩ {z | logarithmic p r a z ≤ c}) :=
  ⟨log_smooth p r a,log_strict p r a,log_compact p r a⟩

theorem log_normalized (h : z ∈ region p r) :
    0 ≤ logarithmic p r (Real.log r) z ∧ (logarithmic p r (Real.log r) z = 0 ↔ z = p) :=
  ⟨barrier_nonneg (show distanceSq p z < r from h) (FubiniStudy.sq_nonneg _),
    (barrier_zero (show distanceSq p z < r from h) (FubiniStudy.sq_nonneg _)).trans
      (distance_zero p z)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
