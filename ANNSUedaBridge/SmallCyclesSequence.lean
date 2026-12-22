module

public import ANNSUedaBridge.SmallCyclesWhole

/-! # ANNS III.3.14–15, IV.7.4. A sequence of cycles and convergence of the largest modulus. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}


variable {f : ℂ → ℂ} {c : ℕ → ℂ}

def CycleAt.maxNorm (h : CycleAt f w) :=
  (Finset.range (minimalPeriod f w)).sup' (Finset.nonempty_range_iff.mpr h.pos.ne')
    (fun j => ‖f^[j] w‖)

theorem CycleAt.bound (h : CycleAt f w) (j : ℕ) : ‖f^[j] w‖ ≤ h.maxNorm := by
  rw [← iterate_mod_minimalPeriod_eq (n := j)]
  exact Finset.le_sup' (fun k => ‖f^[k] w‖) (Finset.mem_range.mpr (Nat.mod_lt _ h.pos))

theorem Small.max_tendsto (h : Small f c) :
    Tendsto (fun k => (h.cycle k).maxNorm) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.shrinks ε he] with k hk
  have hn : 0 ≤ (h.cycle k).maxNorm :=
    (norm_nonneg _).trans ((h.cycle k).bound 0)
  rw [dist_zero_right,Real.norm_of_nonneg hn]
  exact (Finset.sup'_lt_iff _).mpr fun j _ => hk j

theorem Small.within (h : Small f c) {P : ℂ → Prop} (hp : ∀ᶠ w in 𝓝 (0:ℂ), P w) :
    ∀ᶠ k in atTop, ∀ j, P (f^[j] (c k)) := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp hp
  filter_upwards [h.shrinks r hr] with k hk j
  exact hs _ (mem_ball_zero_iff.mpr (hk j))

theorem Normalized.cycles (h : Normalized P d μ) (hu : ‖μ‖ = 1) (hm : Aperiodic μ)
    (ha : 1 < A) (hc : Cremer d A μ) : ∃ c : ℕ → ℂ, Small (value P) c := by
  obtain ⟨ε,_,he,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose c hd hl hr using fun k => h.small_cycle hu hm ha hc (he k) k
  refine ⟨c,hd,tendsto_atTop_mono (fun k => (hl k).le) tendsto_id,?_⟩
  intro a ha'
  filter_upwards [ht.eventually (gt_mem_nhds ha')] with k hk j
  exact (hr k j).trans hk

end
end ANNS.ChapterIII.SmallCycles
