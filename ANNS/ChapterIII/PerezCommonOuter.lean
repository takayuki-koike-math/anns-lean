module

public import ANNS.ChapterIII.PerezNormalizedExterior

/-! # ANNS III.3.23(ii). A uniform outer collar -/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

/-- A compact set away from the filled limit has inverse images uniformly
separated from the closed unit disk. -/
theorem inverse_gap {h : ℕ → OpenPartialHomeomorph ℂ ℂ} {H : OpenPartialHomeomorph ℂ ℂ}
    {V C : Set ℂ} (hH : ExteriorHolomorphic V H)
    (hi : TendstoLocallyUniformlyOn (fun i y => (h i).symm y) H.symm atTop H.target)
    (hc : IsCompact C) (hs : C ⊆ H.target) :
    ∃ r : ℝ, 1 < r ∧ ∀ᶠ i in atTop, ∀ y ∈ C, r < ‖(h i).symm y‖ := by
  by_cases he : C.Nonempty
  · obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn he (H.continuousOn_symm.mono hs).norm
    have hx' := hH.toExterior.source_iff.mp (H.map_target (hs hx))
    let δ := (‖H.symm x‖ - 1) / 2
    have hp : 0 < δ := by unfold δ; linarith
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact H.open_target).mp hi C hs hc
    refine ⟨1 + δ,lt_add_of_pos_right _ hp,?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hp] with i he' y hy
    have ht := he' y hy
    have hb : ‖H.symm y‖ - ‖(h i).symm y‖ < δ := by
      rw [dist_eq_norm] at ht
      exact (norm_sub_norm_le _ _).trans_lt ht
    have hxy : ‖H.symm x‖ ≤ ‖H.symm y‖ := hm hy
    unfold δ at hb ⊢
    linarith
  · exact ⟨2,by norm_num,Eventually.of_forall fun _ y hy => (he ⟨y,hy⟩).elim⟩

/-- The same outside collar works for all sufficiently late maps. In the
bounded disk containing the collar images, apply the inverse gap to the
closed complement of the given open neighbourhood. -/
theorem uniform_outer_collar {h : ℕ → OpenPartialHomeomorph ℂ ℂ}
    {H : OpenPartialHomeomorph ℂ ℂ} {U : ℕ → Set ℂ} {V W : Set ℂ} {R : ℝ}
    (hh : ∀ i, ExteriorHolomorphic (U i) (h i))
    (hk : ∀ i, (0 : ℂ) ∈ U i) (hr : 0 < R) (hs : ∀ i, U i ⊆ ball 0 R)
    (hH : ExteriorHolomorphic V H)
    (hi : TendstoLocallyUniformlyOn (fun i y => (h i).symm y) H.symm atTop H.target)
    (ho : IsOpen W) (hv : V ⊆ W) :
    ∃ r : ℝ, 1 < r ∧ ∀ᶠ i in atTop, ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → h i z ∈ W := by
  let C := closedBall (0 : ℂ) (R * 2) ∩ Wᶜ
  have hc : IsCompact C := (isCompact_closedBall _ _).inter_right ho.isClosed_compl
  have hv' : C ⊆ H.target := by
    rw [hH.target]
    exact inter_subset_right.trans (compl_subset_compl.mpr hv)
  obtain ⟨r,hr',hg⟩ := inverse_gap hH hi hc hv'
  refine ⟨min 2 r,lt_min (by norm_num) hr',?_⟩
  filter_upwards [hg] with i hgap z hz hz'
  by_contra hn
  have hB : h i z ∈ closedBall (0 : ℂ) (R * 2) := by
    rw [mem_closedBall,dist_zero_right]
    exact ((hh i).growth (hk i) (hs i)).2.2 z hz |>.trans
      (mul_le_mul_of_nonneg_left (lt_min_iff.mp hz').1.le hr.le)
  have hlow := hgap _ ⟨hB,hn⟩
  rw [(h i).left_inv ((hh i).toExterior.source_iff.mpr hz)] at hlow
  exact (lt_min_iff.mp hz').2.not_ge hlow.le

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
