module

public import ANNS.ChapterIII.HartogsDifference

/-! # ANNS Mini-Exercise III.1.21. Induction in the Appendix, pp.897–898 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U : Set E} {f : E → ℂ → ℂ} {r R M : ℝ}

omit [FiniteDimensional ℂ E] [NormedSpace ℂ E] [NormedAddCommGroup E] in
theorem appendix_1_21_uniform (hR : 0 < R) (hv : ∀ z ∈ U, DifferentiableOn ℂ (f z) (ball 0 R))
    (hb : ∀ z ∈ U, ∀ w ∈ ball (0 : ℂ) R, ‖f z w‖ ≤ M) (n : ℕ) :
    TendstoUniformlyOn (fun w z ↦ difference (f z) n w) (fun z ↦ coeff (f z) n) (𝓝[≠] 0) U := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he := ((error_tendsto M R n).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))).eventually
    (gt_mem_nhds hε)
  filter_upwards [he,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hR)]
    with w hw h0 hw' z hz
  rw [dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt (difference_error n (hv z hz) (hb z hz) (by simpa [mem_ball] using hw') h0) hw

theorem mini_exercise_1_21 (hU : IsOpen U) (hR : 0 < R)
    (hh : ∀ w ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (fun z ↦ f z w) U)
    (hv : ∀ z ∈ U, DifferentiableOn ℂ (f z) (ball 0 R))
    (hb : ∀ z ∈ U, ∀ w ∈ ball (0 : ℂ) R, ‖f z w‖ ≤ M) (n : ℕ) :
    DifferentiableOn ℂ (fun z ↦ coeff (f z) n) U := by
  let _ := FiniteDimensional.proper ℂ E
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hd (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) :
        DifferentiableOn ℂ (fun z ↦ difference (f z) n w) U := by
      have hs := DifferentiableOn.fun_sum (u := Finset.range n)
        (A := fun k z ↦ coeff (f z) k * w^k) (𝕜 := ℂ) (s := U)
        (fun k hk ↦ (ih k (Finset.mem_range.mp hk)).mul_const _)
      simp only [difference,div_eq_mul_inv]
      exact ((hh w hw).sub hs).mul_const (w^n)⁻¹
    obtain ⟨w,hw⟩ := Filter.exists_seq_tendsto (𝓝[≠] (0:ℂ))
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (hw.eventually (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hR)))
    have ht : TendstoUniformlyOn (fun k z ↦ difference (f z) n (w (k+N)))
        (fun z ↦ coeff (f z) n) atTop U := by
      intro V hV
      exact (hw.comp (tendsto_add_atTop_nat N)).eventually (appendix_1_21_uniform hR hv hb n V hV)
    exact (Oka.Preparation.holomorphic_locally_uniform_limit_fderiv hU
      (fun k ↦ hd (w (k+N)) (hN (k+N) (by omega))) ht.tendstoLocallyUniformlyOn).1

end ANNS.ChapterIII.Hartogs
