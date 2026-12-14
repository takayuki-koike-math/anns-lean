module

public import ANNS.ChapterI.LocalFlows
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Unconditional continuity and time regularity of local ODE flows

These results discharge parts of the route towards Lee D.5. Joint continuity
near the initial time is proved for the actual ODE solution family, by
Picard–Lindelöf and uniqueness. Time regularity holds on the whole interval.
Neither statement asserts differentiability with respect to the initial point.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Function
open scoped Topology NNReal ContDiff

namespace ANNS.LocalFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Ck vector field makes every integral curve C(k+1), throughout its open interval. -/
theorem contDiffOn_curve {U : Set E} {I : Set ℝ} (hI : IsOpen I)
    {v : E → E} {γ : ℝ → E} (hm : MapsTo γ I U)
    (hd : ∀ t ∈ I, HasDerivAt γ (v (γ t)) t) (n : ℕ)
    (hv : ContDiffOn ℝ n v U) : ContDiffOn ℝ (n + 1) γ I := by
  have hc : ContinuousOn γ I := fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr ((hv.continuousOn.comp hc hm).congr (fun t ht ↦ (hd t ht).deriv))
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hprev := ih hv.of_succ
    exact (hv.comp hprev hm).congr (fun t ht ↦ (hd t ht).deriv)

/-- This part of flow regularity is independent of the Lee D.5 input. -/
theorem IsTimeFlow.contDiffOn_time {U V : Set E} {ε : ℝ} {v : E → E} {φ : ℝ → E → E}
    (hφ : IsTimeFlow v U V ε φ) (n : ℕ) (hv : ContDiffOn ℝ n v U) {x : E} (hx : x ∈ V) :
    ContDiffOn ℝ (n + 1) (fun t ↦ φ t x) (Ioo (-ε) ε) :=
  contDiffOn_curve isOpen_Ioo (fun t ht ↦ hφ.mapsTo t ht x hx) (hφ.hasDeriv x hx) n hv

/-- Picard–Lindelöf supplies a jointly continuous actual time flow on a smaller open rectangle. -/
theorem exists_continuous_timeFlow [CompleteSpace E] {U : Set E} (hU : IsOpen U)
    {v : E → E} (hv : ContDiffOn ℝ 1 v U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε V φ, x₀ ∈ V ∧ IsTimeFlow v U V ε φ ∧
      ContinuousOn (uncurry φ) (Ioo (-ε) ε ×ˢ V) := by
  obtain ⟨δ, hδ, a, r, L, K, hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one (hv.contDiffAt (hU.mem_nhds hx₀))
  obtain ⟨α, hα, hcα⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  let φ : ℝ → E → E := fun t x ↦ α (x, t)
  have hα' : ∀ x ∈ closedBall x₀ r, φ 0 x = x ∧
      ∀ t ∈ Icc (-δ) δ, HasDerivWithinAt (fun s ↦ φ s x) (v (φ t x)) (Icc (-δ) δ) t := by
    simpa only [zero_sub, zero_add] using hα
  have hc : ContinuousOn (uncurry φ) (Icc (-δ) δ ×ˢ closedBall x₀ r) := by
    simp only [zero_sub, zero_add] at hcα
    apply hcα.comp continuous_swap.continuousOn
    intro z hz
    exact ⟨hz.2, hz.1⟩
  have hc0 : ContinuousAt (uncurry φ) (0, x₀) :=
    hc.continuousAt (prod_mem_nhds (Icc_mem_nhds (neg_neg_of_pos hδ) hδ)
      (closedBall_mem_nhds x₀ (by exact_mod_cast hr)))
  have hi : uncurry φ (0, x₀) = x₀ := (hα' x₀ (mem_closedBall_self r.property)).1
  have hpre : (uncurry φ) ⁻¹' U ∈ 𝓝 (0, x₀) :=
    hc0.preimage_mem_nhds (by rw [hi]; exact hU.mem_nhds hx₀)
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hpre
    (prod_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hδ) hδ)
      (ball_mem_nhds x₀ (by exact_mod_cast hr))))
  have hrect (t : ℝ) (ht : t ∈ Ioo (-ρ) ρ) (x : E) (hx : x ∈ ball x₀ ρ) :
      φ t x ∈ U ∧ t ∈ Ioo (-δ) δ ∧ x ∈ ball x₀ r := by
    apply hb (a := (t, x))
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht, hx⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_neg_of_pos hρ, hρ⟩
  refine ⟨ρ, ball x₀ ρ, φ, mem_ball_self hρ, ?_, ?_⟩
  · refine ⟨hρ, hU, isOpen_ball, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [← (hα' x (ball_subset_closedBall (hrect 0 h0 x hx).2.2)).1]
      exact (hrect 0 h0 x hx).1
    · intro x hx
      exact (hα' x (ball_subset_closedBall (hrect 0 h0 x hx).2.2)).1
    · intro t ht x hx
      exact (hrect t ht x hx).1
    · intro x hx t ht
      have hh := hrect t ht x hx
      exact ((hα' x (ball_subset_closedBall hh.2.2)).2 t (Ioo_subset_Icc_self hh.2.1)).hasDerivAt
        (Icc_mem_nhds hh.2.1.1 hh.2.1.2)
  · apply hc.mono
    intro z hz
    have hh := hrect z.1 hz.1 z.2 hz.2
    exact ⟨Ioo_subset_Icc_self hh.2.1, ball_subset_closedBall hh.2.2⟩

/-- Every time flow is jointly continuous at its initial points; continuity is not assumed. -/
theorem IsTimeFlow.continuousAt_initial [CompleteSpace E]
    {U V : Set E} {ε : ℝ} {v : E → E} {φ : ℝ → E → E}
    (hφ : IsTimeFlow v U V ε φ) (hv : ContDiffOn ℝ 1 v U) {x : E} (hx : x ∈ V) :
    ContinuousAt (uncurry φ) (0, x) := by
  obtain ⟨δ, W, ψ, hxW, hψ, hcψ⟩ :=
    exists_continuous_timeFlow hφ.open_target hv (hφ.domain_subset hx)
  have hmin : 0 < min ε δ := lt_min hφ.time_pos hψ.time_pos
  apply (hcψ.continuousAt (prod_mem_nhds
    (Ioo_mem_nhds (neg_neg_of_pos hψ.time_pos) hψ.time_pos)
    (hψ.open_domain.mem_nhds hxW))).congr_of_eventuallyEq
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hmin) hmin)
    (inter_mem (hφ.open_domain.mem_nhds hx) (hψ.open_domain.mem_nhds hxW))] with z hz
  exact hφ.unique hψ hv z.2 hz.2 z.1 hz.1

end ANNS.LocalFlows
