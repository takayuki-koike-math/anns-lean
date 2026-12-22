module

public import ANNS.ChapterIII.TraceGreen

/-! # ANNS III.2.82. Global smooth extensions of the local approximants, with pointwise control on the interior. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

open Positivity OneOne Levi Hypersurface Jet MeasureCoefficients TensorProduct Complex
open scoped TensorProduct

variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

open Mollifier
open scoped Convolution
variable {s t r : ℝ} {g : H n → ℝ} {u : H n → WithBot ℝ} {V U : Set (H n)}

variable {K : Set (H n)}

def approxOn (K : Set (H n)) (r : ℝ) (u : H n → WithBot ℝ) (j : ℕ) :=
  smooth (radius r j) (K.indicator (cut (-(j:ℝ)) u))

theorem approxOn_eq (h : closedBall x r ⊆ K) (hr : 0 < r) (j : ℕ) :
    approxOn K r u j x = approx r u j x :=
  smooth_eqOn (radius_pos hr j) (fun _ hy ↦ indicator_of_mem
    (h (closedBall_subset_closedBall (radius_le hr.le j) hy)) _)

theorem approxOn_smooth (hu : Psh K u) (hk : IsCompact K) (hr : 0 < r) (j : ℕ) :
    ContDiff ℝ ∞ (approxOn K r u j) :=
  smooth_contDiff (radius_pos hr j) ((integrable_indicator_iff hk.measurableSet).mpr
    (cut_integrable hk hu.upper Subset.rfl hk.measurableSet hk.measure_lt_top _)).locallyIntegrable

theorem approxOn_psh (hu : Psh K u) (hk : IsCompact K) (hr : 0 < r)
    (ho : IsOpen V) (h : Room V r K) (j : ℕ) :
    Psh V (Plane.ofReal (approxOn K r u j)) :=
  (approx_smooth hu ho hk h hr j).2.congr ho
    (fun _ hy ↦ congrArg (fun a : ℝ ↦ (a:WithBot ℝ)) (approxOn_eq (h _ hy) hr j).symm)

theorem approx_lower (hu : Psh K u) (h : closedBall x r ⊆ K) (hr : 0 < r)
    {b : ℝ} (he : u x = b) (j : ℕ) : b ≤ approxOn K r u j x := by
  rw [approxOn_eq h hr,← WithBot.coe_le_coe,← he]
  exact (cut_order _ u x).2.trans (WithBot.coe_le_coe.mpr (center_le hu (radius_pos hr j)
    ((closedBall_subset_closedBall (radius_le hr.le j)).trans h) _))

theorem approx_upper (hu : Psh K u) (h : closedBall x r ⊆ K) (hr : 0 < r)
    {c : ℝ} (hc : ∀ y ∈ K,cut 0 u y ≤ c) (j : ℕ) : approxOn K r u j x ≤ c := by
  rw [approxOn_eq h hr]
  exact smooth_le hu.upper (radius_pos hr j)
    ((closedBall_subset_closedBall (radius_le hr.le j)).trans h)
    (le_trans (by simp : -(j:ℝ) ≤ 0) (cut_le.mp (hc x (h (mem_closedBall_self hr.le)))).1)
    (fun _ hy ↦ (cut_le.mp (hc _ (h (closedBall_subset_closedBall (radius_le hr.le j) hy)))).2)

theorem approx_converges (hu : Psh K u) (h : closedBall x r ⊆ K) (hr : 0 < r)
    {b : ℝ} (he : u x = b) : Tendsto (fun j ↦ approxOn K r u j x) atTop (𝓝 b) := by
  apply tendsto_order.mpr
  refine ⟨fun d hd ↦ Eventually.of_forall (fun j ↦ hd.trans_le (approx_lower hu h hr he j)),?_⟩
  intro d hd
  obtain ⟨c,hbc,hcd⟩ := exists_between hd
  have h₀ := hu.upper x (h (mem_closedBall_self hr.le)) _
    (he.trans_lt (WithBot.coe_lt_coe.mpr hbc))
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (closedBall_mem_nhds x hr) h)] at h₀
  obtain ⟨t,ht,hsub⟩ := small_balls h₀
  filter_upwards [(radius_tendsto hr).eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-c))] with j hj hj'
  rw [approxOn_eq h hr]
  exact lt_of_le_of_lt (smooth_le hu.upper (radius_pos hr j)
    ((closedBall_subset_closedBall (radius_le hr.le j)).trans h) (neg_le.mp hj')
    (fun y hy ↦ (show u y < c from hsub (closedBall_subset_closedBall (le_of_lt hj) hy)).le)) hcd

end ANNS.ChapterIII.Plurisubharmonic.Representation
