module

public import ANNS.ChapterIII.TotalDegree

/-! # ANNS III.1.18. Local uniform series with the ANNS order of summation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.PowerSeries

open Filter Set Metric
open scoped Topology NNReal Classical
open Hardy
variable {ι : Type} [Fintype ι] {f : (ι → ℂ) → ℂ} {x : ι → ℂ} {D : Set (ι → ℂ)}

theorem uniformSeries_of_analytic (hD : IsOpen D) (hf : AnalyticOnNhd ℂ f D) :
    UniformSeries D f := by
  intro x hx
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp hD x hx
  let K := closedBall x (R/2)
  let _ := isCompact_iff_compactSpace.mp (isCompact_closedBall x (R/2))
  let L := EuclideanSpace.equiv ι ℂ
  let g (w : W ι) := f (L w + x)
  let u (z : K) := L.symm (z.val-x)
  have ha (w) (hw : L w + x ∈ D) : AnalyticAt ℂ g w :=
    (hf _ hw).comp (f := fun v ↦ L v + x) ((L.analyticAt w).add analyticAt_const)
  have h (t : ℂ) (ht : ‖t‖ ≤ 1) (z : K) : AnalyticAt ℂ g (t • u z) := by
    apply ha
    apply hsub
    change L (t • L.symm (z.val-x)) + x ∈ ball x R
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,map_smul,L.apply_symm_apply,norm_smul]
    have hz : ‖z.val-x‖ ≤ R/2 := by rw [← dist_eq_norm];exact z.property
    exact ((mul_le_of_le_one_left (norm_nonneg _) ht).trans hz).trans_lt (half_lt_self hR)
  obtain ⟨P,hP⟩ := ha 0 (by simpa only [map_zero,zero_add] using hx)
  have hu : Continuous u := L.symm.continuous.comp (continuous_subtypeVal.sub continuous_const)
  have hs := radial_uniform hP hu h
  refine ⟨ball x (R/2),isOpen_ball,mem_ball_self (half_pos hR),
    (ball_subset_ball (half_lt_self hR).le).trans hsub,coefficients P,?_⟩
  intro V hV
  have ht := (tendsto_finset_range.comp (tendsto_add_atTop_nat 1)).eventually (hs V hV)
  filter_upwards [ht] with N hN z hz
  have he := hN ⟨z,ball_subset_closedBall hz⟩
  rw [sumTo_blocks]
  simpa only [g,u,L.apply_symm_apply,sub_add_cancel,Function.comp_apply] using he

theorem uniformSeries_iff (hD : IsOpen D) : UniformSeries D f ↔ AnalyticOnNhd ℂ f D :=
  ⟨UniformSeries.analytic,uniformSeries_of_analytic hD⟩

theorem theorem_1_18_i_ii {n : ℕ} {Ω : Set (Fin n → ℂ)} {g : (Fin n → ℂ) → ℂ}
    (hΩ : IsOpen Ω) : Hartogs.Separate Ω g ↔ UniformSeries Ω g :=
  (Hartogs.separate_iff_analytic hΩ).trans (uniformSeries_iff hΩ).symm

theorem remark_1_23_separate {n : ℕ} {Ω : Set (Fin n → ℂ)} {g : (Fin n → ℂ) → ℂ}
    (hΩ : IsOpen Ω) (hg : Hartogs.Separate Ω g) {R : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    (h : {z : Fin n → ℂ | ∀ i, ‖z i‖ < R i} ⊆ Ω) :
    ∃ c : (Fin n → ℕ) → ℂ,
    (∀ z : Fin n → ℂ, (∀ i, ‖z i‖ < R i) →
      Summable (fun a ↦ ‖c a * ∏ i, z i ^ a i‖) ∧
      HasSum (fun a ↦ c a * ∏ i, z i ^ a i) (g z)) ∧
      TendstoLocallyUniformlyOn
        (fun T : Finset (Fin n → ℕ) ↦ fun z ↦ ∑ a ∈ T, c a * ∏ i, z i ^ a i)
        g atTop {z | ∀ i, ‖z i‖ < R i} :=
  remark_1_23_coordinates hR ((hg.analytic hΩ).mono h)

end ANNS.ChapterIII.PowerSeries
