module

public import ANNS.ChapterIII.SoftRamp

/-! # ANNS III.2.113, 135. A symmetric regularized maximum, with a bound independent of cardinality. -/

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

variable {ι : Type} [Fintype ι]

def speed (j : ℕ) : ℝ := j + 1

theorem speed_one (j : ℕ) : 1 ≤ speed j := by unfold speed; simp
theorem speed_pos (j : ℕ) : 0 < speed j := lt_of_lt_of_le zero_lt_one (speed_one j)

def width (j : ℕ) : ℝ := 2 / speed j

theorem width_pos (j : ℕ) : 0 < width j := div_pos (by norm_num) (speed_pos _)
theorem speed_width (j : ℕ) : speed j * width j = 2 :=
  mul_div_cancel₀ _ (speed_pos j).ne'

theorem width_le (j : ℕ) : width j ≤ 2 :=
  div_le_self (by norm_num) (speed_one _)

theorem width_zero : Tendsto width atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun j : ℕ =>
    show (j : ℝ) ≤ speed j by unfold speed; simp) tendsto_natCast_atTop_atTop)

def level (j : ℕ) (u : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ramp (2 + speed j * (u i - t))

theorem level_smooth (j : ℕ) : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => level j z.1 z.2) := by
  unfold level
  exact ContDiff.sum fun _ _ => ramp_contDiff.comp (by fun_prop)

theorem level_mono (j : ℕ) {u v : ι → ℝ} (h : u ≤ v) (t : ℝ) :
    level j u t ≤ level j v t :=
  Finset.sum_le_sum fun i _ => ramp_mono (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (h i) _) (speed_pos _).le) _)

theorem level_anti (j : ℕ) (u : ι → ℝ) : Antitone (level j u) := by
  intro s t h
  apply Finset.sum_le_sum
  intro i _
  exact ramp_mono (by gcongr; exact speed_pos j |>.le)

theorem level_has_pos {j : ℕ} {u : ι → ℝ} {s : ℝ} (hp : 0 < level j u s) :
    ∃ i, 0 < ramp (2 + speed j * (u i - s)) := by
  by_contra! h
  exact hp.not_ge (Finset.sum_nonpos fun i _ => h i)

theorem level_lt {j : ℕ} {u : ι → ℝ} {s t : ℝ} (hst : s < t) (hp : 0 < level j u s) :
    level j u t < level j u s := by
  obtain ⟨k, hk⟩ := level_has_pos hp
  have aux (i : ι) : 2 + speed j * (u i - t) < 2 + speed j * (u i - s) := by
    have := speed_pos j
    gcongr
  exact Finset.sum_lt_sum (fun i _ => ramp_mono (aux i).le)
    ⟨k, Finset.mem_univ k, ramp_lt (aux k) hk⟩

theorem level_zero {j : ℕ} {u : ι → ℝ} {t : ℝ} (h : ∀ i, u i + width j ≤ t) :
    level j u t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply ramp_zero
  have hi := mul_le_mul_of_nonneg_left (h i) (speed_pos j).le
  linarith [speed_width j]

theorem level_one (j : ℕ) (u : ι → ℝ) (i : ι) :
    1 ≤ level j u (u i) := by
  have hs : ramp (2 + speed j * (u i - u i)) = 1 := by simp [ramp_two]
  rw [← hs]
  exact Finset.single_le_sum
    (f := fun k => ramp (2 + speed j * (u k - u i))) (fun _ _ => ramp_nn _) (Finset.mem_univ i)

variable [Nonempty ι]

theorem level_exists (j : ℕ) (u : ι → ℝ) : ∃ t, level j u t = 1 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hz : level j u (u k + width j) = 0 :=
    level_zero fun i => add_le_add_left (hk i (Finset.mem_univ _)) _
  have hc : Continuous (level j u) :=
    (level_smooth j).continuous.comp (continuous_const.prodMk continuous_id)
  exact intermediate_value_univ (u k + width j) (u k) hc (show 1 ∈ Icc _ _ from
    ⟨hz.le.trans zero_le_one, level_one _ _ _⟩)

def softMax (j : ℕ) (u : ι → ℝ) : ℝ := (level_exists j u).choose

theorem level_eq (j : ℕ) (u : ι → ℝ) : level j u (softMax j u) = 1 :=
  (level_exists _ _).choose_spec

theorem softMax_le_iff {j : ℕ} {u : ι → ℝ} {t : ℝ} :
    softMax j u ≤ t ↔ level j u t ≤ 1 := by
  constructor
  · exact fun h => (level_anti j u h).trans (level_eq j u).le
  intro h
  by_contra! hs
  have ht := (level_eq j u).ge.trans (level_anti j u hs.le)
  exact (level_lt hs (lt_of_lt_of_le zero_lt_one ht)).not_ge
    (h.trans (level_eq j u).ge)

theorem le_softMax_iff {j : ℕ} {u : ι → ℝ} {t : ℝ} :
    t ≤ softMax j u ↔ 1 ≤ level j u t := by
  constructor
  · exact fun h => (level_eq j u).ge.trans (level_anti j u h)
  intro h
  by_contra! hs
  exact (level_lt hs (lt_of_lt_of_le zero_lt_one (level_eq j u).ge)).not_ge
    ((level_eq j u).le.trans h)

theorem softMax_eq {j : ℕ} {u : ι → ℝ} {t : ℝ} (h : level j u t = 1) :
    softMax j u = t :=
  le_antisymm (softMax_le_iff.mpr h.le) (le_softMax_iff.mpr h.ge)

theorem entry_le (j : ℕ) (u : ι → ℝ) (i : ι) : u i ≤ softMax j u :=
  le_softMax_iff.mpr (level_one j u i)

theorem softMax_bound {j : ℕ} {u : ι → ℝ} {t : ℝ} (h : ∀ i, u i ≤ t) :
    softMax j u ≤ t + width j :=
  softMax_le_iff.mpr ((level_zero fun i => add_le_add_left (h i) _).le.trans zero_le_one)

end ANNS.ChapterIII.MetricRegularization

