module

public import ANNS.ChapterIII.SoftLevel

/-! # ANNS III.2.113, 135. Convexity, translation equivariance and decrease as the cutoff narrows. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open ANNS.RegularizedMax Set Function Filter Topology
open scoped ContDiff Topology Classical

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem softMax_mono (j : ℕ) : Monotone (softMax (ι := ι) j) := by
  intro u v huv
  exact softMax_le_iff.mpr ((level_mono j huv _).trans (level_eq j v).le)

theorem softMax_anti (u : ι → ℝ) : Antitone (fun j => softMax j u) := by
  intro j k hjk
  apply softMax_le_iff.mpr
  apply le_trans _ (level_eq j u).le
  apply Finset.sum_le_sum
  intro i _
  apply ramp_mono
  have h : speed j ≤ speed k := by unfold speed; gcongr
  exact add_le_add_right (mul_le_mul_of_nonpos_right h (sub_nonpos.mpr (entry_le _ _ i))) _

theorem softMax_add (j : ℕ) (u : ι → ℝ) (b : ℝ) :
    softMax j (fun i => u i + b) = softMax j u + b := by
  apply softMax_eq
  simpa only [level, add_sub_add_right_eq_sub] using level_eq j u

theorem softMax_convex (j : ℕ) : ConvexOn ℝ univ (softMax (ι := ι) j) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => softMax_le_iff.mpr ?_⟩
  let s := softMax j u
  let t := softMax j v
  have h1 : a * level j u s + b * level j v t = 1 := by
    rw [show level j u s = 1 from level_eq j u, show level j v t = 1 from level_eq j v,
      mul_one, mul_one, hab]
  apply le_trans _ h1.le
  unfold level
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e : 2 + speed j * ((a • u + b • v) i - (a • s + b • t)) =
      a • (2 + speed j * (u i - s)) + b • (2 + speed j * (v i - t)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -2 * hab
  change ramp (2 + speed j * ((a • u + b • v) i - (a • s + b • t))) ≤ _
  rw [e]
  exact ramp_convex.2 (mem_univ _) (mem_univ _) ha hb hab

theorem softMax_converges {u : ℕ → ι → ℝ} {v : ι → ℝ} {k : ι}
    (hu : ∀ i, Tendsto (fun j => u j i) atTop (𝓝 (v i))) (hk : ∀ i, v i ≤ v k) :
    Tendsto (fun j => softMax j (u j)) atTop (𝓝 (v k)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hu k)
    (show Tendsto (fun j => softMax j v + ‖u j - v‖) atTop (𝓝 (v k)) from ?_)
    (Eventually.of_forall fun j => entry_le j (u j) k)
  · filter_upwards with j
    rw [← softMax_add]
    apply softMax_mono
    intro i
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (norm_le_pi_norm (u j - v) i))
  have hv : Tendsto (fun j => softMax j v) atTop (𝓝 (v k)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_const_nhds (x := v k)).add width_zero)
      (fun j => entry_le j v k) (fun _ => softMax_bound hk)
  have hw : Tendsto u atTop (𝓝 v) := tendsto_pi_nhds.mpr hu
  simpa using hv.add (hw.sub_const v).norm

end ANNS.ChapterIII.MetricRegularization
