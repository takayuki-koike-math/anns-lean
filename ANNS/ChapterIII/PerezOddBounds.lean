module

public import ANNS.ChapterIII.PerezOddBase

/-! # ANNS III.3.22. Diameter and constant term from an exterior coefficient bound

The reduction uses only the first negative Laurent coefficient of a normalized
univalent exterior map. The bound is an explicit premise of these lemmas.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Set Metric Filter
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {a : ℂ}

/-- The normalized exterior map to which the first coefficient bound applies.
This construction itself is independent of any area estimate. -/
theorem odd_exterior (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (ha : a ∈ K) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ F 0 = 1 ∧
      InjOn (fun z : ℂ => z * F z⁻¹) {z : ℂ | 1 < ‖z‖} ∧
      2 * deriv (dslope F 0) 0 * regularPart h 0 = deriv (regularPart h) 0 - a := by
  obtain ⟨B,hd,hb,hB⟩ := hh.odd_root hk ha
  refine ⟨fun t => B (t ^ 2), sq_regular hd, by simpa using hb, hh.odd_injective hk ha hB, ?_⟩
  have hc := (hh.regularPart_unit hk).2 0 (mem_ball_self zero_lt_one)
  rw [sq_coefficient (hd.differentiableAt (ball_mem_nhds _ zero_lt_one)),
    hh.odd_coefficient hk hd hb hB, div_mul_cancel₀ _ hc]

/-- Every omitted point is at distance at most twice the modulus of the
leading coefficient from the constant term. -/
theorem omitted_dist_of_first (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (ha : a ∈ K)
    (first : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → F 0 = 1 →
      InjOn (fun z : ℂ => z * F z⁻¹) {z : ℂ | 1 < ‖z‖} →
        ‖deriv (dslope F 0) 0‖ ≤ 1) :
    ‖deriv (regularPart h) 0 - a‖ ≤ 2 * ‖regularPart h 0‖ := by
  obtain ⟨F,hd,hf,hi,he⟩ := hh.odd_exterior hk ha
  rw [← he, norm_mul, norm_mul, Complex.norm_two]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
    (first F hd hf hi)) (norm_nonneg _)

/-- The bounds on the constant term and the diameter in (264), reduced to
the first negative coefficient estimate for normalized exterior maps. -/
theorem diameter_of_first (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (first : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → F 0 = 1 →
      InjOn (fun z : ℂ => z * F z⁻¹) {z : ℂ | 1 < ‖z‖} →
        ‖deriv (dslope F 0) 0‖ ≤ 1) :
    ‖deriv (regularPart h) 0‖ ≤ 2 * ‖regularPart h 0‖ ∧
    Metric.diam K ≤ 4 * ‖regularPart h 0‖ := by
  have hs : K ⊆ closedBall (deriv (regularPart h) 0) (2 * ‖regularPart h 0‖) := by
    intro a ha
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact hh.omitted_dist_of_first hk ha first
  refine ⟨by simpa using hh.omitted_dist_of_first hk hk first, ?_⟩
  have hd := diam_le_of_subset_closedBall (by positivity) hs
  linarith

theorem diameter_of_coefficient (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (first : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) →
      InjOn (fun z : ℂ => z * F z⁻¹) {z : ℂ | 1 < ‖z‖} →
        ‖deriv (dslope F 0) 0‖ ≤ ‖F 0‖) :
    ‖deriv (regularPart h) 0‖ ≤ 2 * ‖regularPart h 0‖ ∧
    Metric.diam K ≤ 4 * ‖regularPart h 0‖ := by
  apply hh.diameter_of_first hk
  intro F hd h1 hi
  simpa only [h1, norm_one] using first F hd hi

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
