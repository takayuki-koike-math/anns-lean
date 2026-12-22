module

public import ANNS.ChapterIII.FiberDegreeDistance

/-! # ANNS III.2.206. The liminf in (242) for bounded positive distances -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Rate

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open Set Function Filter Topology
open scoped Real Topology
variable {d f : ℕ → ℝ} {C D a b c : ℝ} {n : ℕ}

def root (d : ℕ → ℝ) (n : ℕ) : ℝ := d n ^ ((n:ℝ)⁻¹)

def alpha (d : ℕ → ℝ) := liminf (root d) atTop

structure Data (d : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < n → 0 < d n
  bound : ∃ D : ℝ, 0 < D ∧ ∀ n, 0 < n → d n ≤ D

theorem root_const (h : 0 < C) : Tendsto (root (fun _ => C)) atTop (𝓝 1) := by
  have e : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  unfold root
  simpa only [Real.rpow_zero,comp_def] using ((Real.continuousAt_const_rpow (a := C) (b := 0)
    h.ne').tendsto.comp e)

theorem Data.root_pos (h : Data d) (n : ℕ) (hn : 0 < n) : 0 < root d n :=
  Real.rpow_pos_of_pos (h.pos _ hn) _

theorem Data.root_pow (h : Data d) (hn : 0 < n) : root d n ^ n = d n :=
  Real.rpow_inv_natCast_pow (h.pos n hn).le hn.ne'

theorem Data.below (h : Data d) : IsBoundedUnder (· ≥ ·) atTop (root d) :=
  isBoundedUnder_of_eventually_ge ((eventually_gt_atTop 0).mono
    fun n hn => (h.root_pos n hn).le)

theorem Data.upper (h : Data d) (hD : 1 < D) : ∀ᶠ n in atTop, root d n < D := by
  obtain ⟨C,hC,hc⟩ := h.bound
  filter_upwards [eventually_gt_atTop 0,(root_const hC).eventually (gt_mem_nhds hD)] with n hn he
  exact lt_of_le_of_lt (Real.rpow_le_rpow (h.pos n hn).le (hc n hn) (by positivity)) he

theorem Data.above (h : Data d) : IsBoundedUnder (· ≤ ·) atTop (root d) :=
  isBoundedUnder_of_eventually_le ((h.upper (by norm_num : (1:ℝ) < 2)).mono fun _ he => he.le)

theorem Data.nonneg (h : Data d) : 0 ≤ alpha d :=
  le_liminf_of_le h.above.isCoboundedUnder_ge
    ((eventually_gt_atTop 0).mono fun n hn => (h.root_pos n hn).le)

theorem Data.le_one (h : Data d) : alpha d ≤ 1 := by
  apply liminf_le_of_le h.below
  intro b hb
  by_contra! hd
  obtain ⟨_,h₁,h₂⟩ := (hb.and (h.upper hd)).exists
  exact h₂.not_ge h₁

theorem Data.eventual (h : Data d) (p : 0 < b) (hb : b < alpha d) :
    ∀ᶠ n in atTop, b^n < d n := by
  filter_upwards [eventually_lt_of_lt_liminf hb h.below,eventually_gt_atTop 0] with n k hn
  rw [← h.root_pow hn]
  exact (pow_lt_pow_iff_left₀ (by positivity) (h.root_pos n hn).le hn.ne').mpr k

end ANNS.ChapterIII.FiberExpansion.Rate

