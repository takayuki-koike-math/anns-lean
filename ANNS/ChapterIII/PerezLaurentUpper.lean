module

public import ANNS.ChapterIII.PerezExteriorComposition
public import Mathlib.Analysis.Complex.AbsMax

/-! # ANNS III.3.22. The upper bound in (264) and uniform growth on the exterior

Write A(t) = t h(1/t) off zero. Only its regularity on the open disk is
needed. There is no extension hypothesis on the unit circle.
-/

@[expose] public section
noncomputable section

open Set Metric
namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {M : ℝ} {A : ℂ → ℂ}

/-- A bound uniform even for a family of compacta contained in the same disk. -/
theorem Exterior.disk_bound (hh : Exterior K h) (hs : K ⊆ ball 0 M)
    (ha : DifferentiableOn ℂ A (ball 0 1))
    (he : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → A t = t * h t⁻¹)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖A z‖ ≤ M := by
  obtain ⟨r,hr,hit⟩ := hh.outer_collar isOpen_ball hs
  rw [mem_ball,dist_zero_right] at hz
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (max_lt hz (inv_lt_one_of_one_lt₀ hr))
  have hzρ : ‖z‖ < ρ := (max_lt_iff.mp hρ).1
  have hρ₀ : 0 < ρ := (norm_nonneg _).trans_lt hzρ
  have ht : ρ⁻¹ < r := (inv_lt_comm₀ hρ₀ (zero_lt_one.trans hr)).mpr (max_lt_iff.mp hρ).2
  have hc : DiffContOnCl ℂ A (ball (0 : ℂ) ρ) :=
    ⟨ha.mono (ball_subset_ball hρ'.le),
      ha.continuousOn.mono (closure_ball_subset_closedBall.trans
        (closedBall_subset_ball hρ'))⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc ?_
    (subset_closure (mem_ball_iff_norm.mpr (by simpa using hzρ)))
  intro t hmem
  have tn : ‖t‖ = ρ := by
    simpa using mem_sphere_iff_norm.mp (frontier_ball_subset_sphere hmem)
  have tt : t ∈ ball (0 : ℂ) 1 := by rwa [mem_ball,dist_zero_right,tn]
  have nt : t ≠ 0 := norm_pos_iff.mp (tn.symm ▸ hρ₀)
  have hi := hit t⁻¹ (by rw [norm_inv,tn]; exact (one_lt_inv₀ hρ₀).mpr hρ')
    (by rwa [norm_inv,tn])
  rw [mem_ball,dist_zero_right] at hi
  rw [he t tt nt,norm_mul,tn]
  exact (mul_le_of_le_one_left (norm_nonneg _) hρ'.le).trans hi.le

/-- The leading coefficient c of the normalized exterior Laurent expansion is at most M. -/
theorem Exterior.leading_le (hh : Exterior K h) (hs : K ⊆ ball 0 M)
    (ha : DifferentiableOn ℂ A (ball 0 1))
    (he : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → A t = t * h t⁻¹)
    {c : ℝ} (hc : A 0 = c) : c ≤ M := by
  have h₀ := hh.disk_bound hs ha he (mem_ball_self zero_lt_one)
  rw [hc,Complex.norm_real,Real.norm_eq_abs] at h₀
  exact (le_abs_self _).trans h₀

/-- The same argument controls the whole exterior, without a boundary trace. -/
theorem Exterior.linear_growth (hh : Exterior K h) (hs : K ⊆ ball 0 M)
    (ha : DifferentiableOn ℂ A (ball 0 1))
    (he : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → A t = t * h t⁻¹)
    {z : ℂ} (hz : 1 < ‖z‖) : ‖h z‖ ≤ M * ‖z‖ := by
  have hz₀ : 0 < ‖z‖ := zero_lt_one.trans hz
  have hin : z⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball,dist_zero_right,norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have t := hh.disk_bound hs ha he hin
  rw [he _ hin (inv_ne_zero (norm_pos_iff.mp hz₀)),inv_inv,norm_mul,norm_inv,
    mul_comm,← div_eq_mul_inv] at t
  exact (div_le_iff₀ hz₀).mp t

end ANNS.ChapterIII.Dynamics.Perez
