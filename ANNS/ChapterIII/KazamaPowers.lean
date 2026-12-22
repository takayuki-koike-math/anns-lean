module

public import ANNS.ChapterIII.KazamaFrechet

/-! # ANNS III.2.198. Failure of (233) makes the rotation differences of some unscaled monomials tend to zero -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence

def values (U : Opens ℂ) : Space U →L[ℂ] C(↥U,ℂ) := (Hol U).subtypeL
def eval (z : U) : Space U →L[ℂ] ℂ := ev z

theorem analytic (f : Space U) : AnalyticOnNhd ℂ (extend (values U f)) U :=
  (show Hol U from f).property

theorem eval_eq (z : U) (f : Space U) : eval z f = values U f z := rfl

theorem values_ext {f g : Space U} (h : ∀ z : U,values U f z = values U g z) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

theorem values_formula (p : stable u U) (f : Space U) (z : U) :
    values U (operator p f) z = values U f (rot p z) - values U f z := rfl

theorem nonzero (h : ‖u‖ = 1) : u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h];exact one_ne_zero)

def power (n : ℕ) : Space starPlane :=
  make (U:=starPlane) (f:=fun w => w^n) (fun _ _ => analyticAt_id.pow n)

theorem power_apply (n : ℕ) (x : starPlane) : values starPlane (power n) x = x.val^n := rfl

theorem power_diff (p : stable u starPlane) (n : ℕ) (x : starPlane) :
    ‖values starPlane (operator p (power n)) x‖ = delta u n * ‖x.val‖^n := by
  rw [values_formula,power_apply,power_apply,delta_eq]
  change ‖(u*x.val)^n-x.val^n‖ = _
  rw [mul_pow,← sub_one_mul,norm_mul,norm_pow]

theorem fast_subsequence (d : ¬ Bound u) :
    ∃ m : ℕ → ℕ, (∀ j, 0 < m j) ∧
      ∀ j, delta u (m j) * ((j:ℝ)+2)^(m j) < 1 / ((j:ℝ)+1) := by
  rw [bound_iff] at d
  push Not at d
  have h (j : ℕ) := d (1 / ((j:ℝ)+1)) ((j:ℝ)+2) (by positivity)
    (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  choose m hm he using h
  exact ⟨m,hm,he⟩

theorem tendsto_powers (p : stable u starPlane) {m : ℕ → ℕ}
    (he : ∀ j,delta u (m j) * ((j:ℝ)+2)^(m j) < 1 / ((j:ℝ)+1)) :
    Tendsto (fun j => (operator p).rangeRestrict (power (m j))) atTop
      (𝓝 ((operator p).rangeRestrict 0)) := by
  rw [map_zero,tendsto_subtype_rng]
  change Tendsto (fun j => D p (power (m j))) atTop (𝓝 0)
  rw [tendsto_subtype_rng,ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hk
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (f:=(Subtype.val : starPlane → ℂ)) continuous_subtypeVal.continuousOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop C)] with j hj hc
  intro z hz
  change dist 0 (values starPlane (operator p (power (m j))) z) < ε
  rw [dist_zero_left,power_diff]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((hC z hz).trans (hc.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)))) _)
        (norm_nonneg _)) ((he j).trans hj)

end ANNS.ChapterIII.Kazama
