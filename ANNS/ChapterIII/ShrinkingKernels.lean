module

public import ANNS.ChapterIII.KernelOrbits

/-! # ANNS III.2.82. Recovering even the minus-infinity values by shrinking radii and lowering the truncation floor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Mollifier

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent Function TopologicalSpace
open scoped ENNReal Convolution

variable {n : ℕ} {U V : Set (H n)} {x y a : H n} {r s t : ℝ} {f g : H n → ℝ} {u : H n → WithBot ℝ}

def radius (r : ℝ) (j : ℕ) : ℝ := r * Plane.eps j

theorem radius_pos (hr : 0 < r) (j : ℕ) : 0 < radius r j := mul_pos hr (Plane.eps_pos j)

theorem radius_anti (hr : 0 ≤ r) : Antitone (radius r) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)) hr

theorem radius_le (hr : 0 ≤ r) (j : ℕ) : radius r j ≤ r := by
  simpa [radius,Plane.eps] using radius_anti hr (Nat.zero_le j)

theorem radius_tendsto (hr : 0 < r) : Tendsto (radius r) atTop (𝓝[>] 0) := by
  have he : Tendsto Plane.eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhdsWithin_iff.mpr ⟨by unfold radius; simpa only [mul_zero] using he.const_mul r,
    Eventually.of_forall (radius_pos hr)⟩

def approx (r : ℝ) (u : H n → WithBot ℝ) (j : ℕ) : H n → ℝ :=
  smooth (radius r j) (cut (-(j:ℝ)) u)

theorem approx_smooth (hu : Psh U u) (ho : IsOpen V) (hk : IsCompact U)
    (h : Room V r U) (hr : 0 < r) (j : ℕ) :
    ContDiffOn ℝ ∞ (approx r u j) V ∧ Psh V (Plane.ofReal (approx r u j)) :=
  smooth_cut hu ho hk (h.mono (radius_le hr.le j)) (radius_pos hr j) _

theorem approx_inf (hu : Psh U u) (h : closedBall x r ⊆ U) (hr : 0 < r) :
    (⨅ j, Plane.ofReal (approx r u j) x) = u x := by
  have hm (j) := (closedBall_subset_closedBall (x := x) (radius_le hr.le j)).trans h
  apply le_antisymm
  · by_contra! e
    obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt e)
    rw [← hc] at e
    obtain ⟨b,hb,hbc⟩ := exists_between e
    obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hb)
    have h₀ := hu.upper x (h (mem_closedBall_self hr.le)) _ hb
    rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (closedBall_mem_nhds x hr) h)] at h₀
    obtain ⟨t,ht,hsub⟩ := small_balls h₀
    obtain ⟨j,hj,hj'⟩ := (((radius_tendsto hr).eventually
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht))).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-b)))).exists
    have he : approx r u j x ≤ b :=
      smooth_le hu.upper (radius_pos hr j) (hm j) (neg_le.mp hj')
        (fun y hy ↦ (show u y < b from hsub (closedBall_subset_closedBall (le_of_lt hj) hy)).le)
    have hjc : c ≤ approx r u j x := WithBot.coe_le_coe.mp (hc.le.trans
      (ciInf_le (OrderBot.bddBelow _) j))
    exact (WithBot.coe_lt_coe.mp hbc).not_ge (hjc.trans he)
  exact le_ciInf fun j ↦ (cut_order _ u x).2.trans (WithBot.coe_le_coe.mpr
    (center_le hu (radius_pos hr j) (hm j) _))

end ANNS.ChapterIII.Plurisubharmonic.Mollifier
