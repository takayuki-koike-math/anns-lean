module

public import ANNSUeda.ChapterV.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # ANNS V.4.4–5. The logarithmic scale is dominated by either comparison in the text. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


def logHeight (r : X → ℝ) (x : X) : ℝ := -Real.log (r x)

def logPower (r : X → ℝ) (a : ℝ) (x : X) : ℝ := logHeight r x ^ a

theorem Scale.log_height (hr : Scale Z r) : Diverges Z (logHeight r) :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hr)

theorem Scale.log_power (hr : Scale Z r) (ha : 0 < a) :
    Slower Z (logHeight r) (power r a) := by
  rw [hr.slower_iff]
  have h := (tendsto_log_mul_rpow_nhdsGT_zero ha).comp hr
  simpa only [logHeight,Function.comp_def,neg_mul,neg_zero] using h.neg

theorem Scale.log_logPower (hr : Scale Z r) (ha : 1 < a) :
    Slower Z (logHeight r) (logPower r a) := by
  intro ε he
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp hr.log_height
  filter_upwards [h.eventually (gt_mem_nhds he),hr.log_height.positive] with x hx hp
  change logHeight r x ^ (-(a-1)) < ε at hx
  rw [neg_sub,Real.rpow_sub hp,Real.rpow_one,div_lt_iff₀ (Real.rpow_pos_of_pos hp a)] at hx
  rw [abs_of_pos hp]
  exact hx.le

theorem Slower.of_log_bound (h : Slower Z (logHeight r) ψ) (hr : Scale Z r)
    (hn : ∀ᶠ x in punctured Z,0 ≤ u x)
    (he : ∀ᶠ x in punctured Z,u x ≤ c - 2 * Real.log (r x)) : Slower Z u ψ := by
  intro ε hp
  filter_upwards [h (ε/3) (by positivity),hr.log_height.eventually (eventually_ge_atTop c),
    hn,he] with x hx hc hu hb
  rw [abs_of_nonneg hu]
  have hl := (le_abs_self _).trans hx
  unfold logHeight at hc hl
  linarith

end
end ANNS.ChapterV
