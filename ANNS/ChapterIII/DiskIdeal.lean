module

public import ANNS.ChapterIII.PlaneVanishing
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # ANNS III.1.38(ii). Vanishing on the closed unit disk -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Vanishing
open Filter Set
open scoped Topology
open Oka.AnalyticSheaf Holomorphic Coherence
open Oka (HolGerm germAt)
variable {Ω : Opens ℂ} {p : Ω} {S : Set ℂ}

open Metric

def disk : Set ℂ := closedBall 0 1

theorem disk_mem {a : ℂ} : a ∈ disk ↔ ‖a‖ ≤ 1 := by
  rw [disk,mem_closedBall,dist_zero_right]

theorem disk_cluster {a : ℂ} (h : ‖a‖ ≤ 1) : ∃ᶠ z in 𝓝[≠] a, z ∈ disk := by
  rcases h.lt_or_eq with ha | ha
  · have he : ∀ᶠ z in 𝓝 a, z ∈ ball (0 : ℂ) 1 :=
      isOpen_ball.eventually_mem (by rw [mem_ball,dist_zero_right];exact ha)
    exact ((he.mono (fun _ hz ↦ ball_subset_closedBall hz)).filter_mono
      nhdsWithin_le_nhds).frequently
  · apply mem_closure_ne_iff_frequently_within.mp
    have i : ball (0 : ℂ) 1 ⊆ disk \ {a} := by
      intro z hz
      refine ⟨ball_subset_closedBall hz,?_⟩
      rintro (rfl : z = a)
      rw [mem_ball,dist_zero_right,ha] at hz
      exact (lt_irrefl _ hz)
    apply closure_mono i
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right,ha]

theorem disk_exterior {a : ℂ} (h : ‖a‖ = 1) : a ∈ closure diskᶜ := by
  rw [closure_compl,disk,interior_closedBall _ one_ne_zero,mem_compl_iff,
    mem_ball,dist_zero_right,h]
  exact lt_irrefl _

theorem disk_inside {a : ℂ} (h : ‖a‖ ≤ 1) : idealAt disk (pt a) = ⊥ :=
  idealAt_cluster (disk_cluster h)

theorem disk_outside {a : ℂ} (h : 1 < ‖a‖) : idealAt disk (pt a) = ⊤ :=
  idealAt_outside ((show IsClosed disk from isClosed_closedBall).isOpen_compl.eventually_mem
    (show a ∉ disk from mt disk_mem.mp (not_le.mpr h)))

theorem disk_not_finite {a : ℂ} (h : ‖a‖ = 1) : ¬ FiniteAt (vanish plane disk) (pt a) :=
  not_finiteAt isClosed_closedBall (disk_inside h.le) (disk_exterior h)

theorem disk_entire_zero (s : Sec (vanish plane disk) ⊤) : s = 0 :=
  entire_zero (disk_cluster (a := 0) (by simp)) s

end ANNS.ChapterIII.Vanishing

namespace ANNS.ChapterIII
open Vanishing Coherence

theorem example_1_38_ii : ¬ Coherent (vanish plane disk) :=
  fun h ↦ disk_not_finite (a := 1) norm_one (h.1 (pt 1))

end ANNS.ChapterIII
