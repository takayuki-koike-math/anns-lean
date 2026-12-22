module

public import ANNS.ChapterIII.PerezNormalizedLimit

/-! # ANNS III.3.23(i). Bounds in the chart at infinity -/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

/-- Filling bounded holes preserves an enclosing closed disk. -/
theorem fill_subset_closedBall {L : Set ℂ} {M : ℝ}
    (hs : L ⊆ closedBall 0 M) (hm : 0 ≤ M) : fill L ⊆ closedBall 0 M := by
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! hn
  let f := fun a : ℝ => a • x
  have hp : 0 < ‖x‖ := hm.trans_lt hn
  have normf (a : ℝ) (ha : 1 ≤ a) : ‖f a‖ = a * ‖x‖ := by
    rw [show f a = a • x from rfl,norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le ha)]
  have hfx : x ∈ f '' Ici 1 := ⟨1, le_rfl, one_smul ℝ x⟩
  have hu : f '' Ici 1 ⊆ Lᶜ := by
    rintro _ ⟨a,ha,rfl⟩ he
    have hm' := hs he
    rw [mem_closedBall,dist_zero_right,normf a ha] at hm'
    exact hn.not_ge ((le_mul_of_one_le_left hp.le ha).trans hm')
  have hc : f '' Ici 1 ⊆ connectedComponentIn Lᶜ x :=
    (isPreconnected_Ici.image f (continuous_id.smul continuous_const).continuousOn).subset_connectedComponentIn hfx hu
  apply (show x ∈ (fill L)ᶜ from outside_fill_iff.mpr ⟨hu hfx,?_⟩) hx
  intro hb
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp hb
  let a := max 1 (R / ‖x‖)
  have ha : 1 ≤ a := le_max_left _ _
  have h := hR (hc (mem_image_of_mem f (show a ∈ Ici 1 from ha)))
  rw [mem_ball,dist_zero_right,normf a ha] at h
  exact h.not_ge ((div_le_iff₀ hp).mp (le_max_right 1 _))

variable {U : Set ℂ} {e : OpenPartialHomeomorph ℂ ℂ} {R : ℝ}

/-- A common chart for the inverse maps, with the bound uniform down to zero. -/
theorem inverse_chart_bound (he : ExteriorHolomorphic U e)
    (h0 : (0 : ℂ) ∈ U) (hr : 0 < R) (hs : U ⊆ ball 0 R)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) R⁻¹) :
    (t ≠ 0 → t⁻¹ ∈ e.target) ∧ ‖inverted e.symm t‖ ≤ R * ‖t‖ := by
  by_cases nt : t = 0
  · simp [nt, inverted_zero]
  have pt := norm_pos_iff.mpr nt
  have hg : R < ‖t⁻¹‖ := by
    rw [mem_ball, dist_zero_right] at ht
    rw [norm_inv]
    exact (lt_inv_comm₀ hr pt).mpr ht
  have hu : t⁻¹ ∉ U := by
    intro h
    have h' := hs h
    rw [mem_ball,dist_zero_right] at h'
    exact hg.not_ge h'.le
  have hx : t⁻¹ ∈ e.target := he.target.symm ▸ hu
  have hv := he.toExterior.inverse_outside hu
  have hb := (he.growth h0 hs).2.2 _ hv
  rw [e.right_inv hx,norm_inv] at hb
  refine ⟨fun _ => hx,?_⟩
  rw [inverted,ite_eq_right nt,norm_inv, inv_le_iff_one_le_mul₀ (zero_lt_one.trans hv)]
  calc
    1 = ‖t‖⁻¹ * ‖t‖ := (inv_mul_cancel₀ pt.ne').symm
    _ ≤ R * ‖e.symm t⁻¹‖ * ‖t‖ := mul_le_mul_of_nonneg_right hb pt.le
    _ = _ := by ring

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
