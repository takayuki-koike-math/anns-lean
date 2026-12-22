module

public import ANNS.ChapterIII.PerezExteriorUniqueness

/-! # ANNS III.3.23(i). Identification of every normalized limit -/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

private theorem regular_representation (H : OpenPartialHomeomorph ℂ ℂ) :
    EqOn (fun z : ℂ => z * regularPart H z⁻¹) H {z : ℂ | 1 < ‖z‖} := by
  intro z hz
  have nz : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
  dsimp only
  rw [regularPart_eval H (inv_ne_zero nz), inv_inv, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]

variable {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {h : ℕ → OpenPartialHomeomorph ℂ ℂ} {H : OpenPartialHomeomorph ℂ ℂ} {d M : ℝ}

/-- The diameter bound prevents the leading coefficient from degenerating at the limit. -/
theorem normalized_exterior_subsequence
    (ht : Tendsto K atTop (𝓝 L)) (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hl : ∀ i, d ≤ Metric.diam (K i : Set ℂ))
    (hH : ExteriorHolomorphic (fill (L : Set ℂ)) H)
    (hn : ∀ i, regularPart (h i) 0 = (‖regularPart (h i) 0‖ : ℂ))
    (hN : regularPart H 0 = (‖regularPart H 0‖ : ℂ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun i => regularPart (h (φ i))) (regularPart H)
        atTop (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun i z => h (φ i) z) H atTop {z : ℂ | 1 < ‖z‖} := by
  have hz : (0 : ℂ) ∈ fill (L : Set ℂ) := by
    have hs' : {(0 : ℂ)} ⊆ (L : Set ℂ) :=
      (NonemptyCompacts.isClosed_supersets {(0 : ℂ)}).mem_of_tendsto ht
        (Eventually.of_forall (fun i => singleton_subset_iff.mpr (hk i)))
    exact subset_fill (hs' rfl)
  obtain ⟨A,φ,hφ,ha,hlo,_,hr,_,hi,hc,ho,_⟩ := exterior_subsequence_onto ht hh hk hs hd hl
  have pos : 0 < ‖A 0‖ := lt_of_lt_of_le (by positivity : 0 < d / 4) hlo
  have ht0 := hr.tendsto_at (mem_ball_self zero_lt_one)
  have hnA : A 0 = (‖A 0‖ : ℂ) := by
    refine tendsto_nhds_unique ht0 ?_
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht0.norm).congr
      (fun i => (hn (φ i)).symm)
  obtain ⟨hb,hb0⟩ := hH.regularPart_unit hz
  have posB := norm_pos_iff.mpr (hb0 0 (mem_ball_self zero_lt_one))
  have he := regular_representation H
  have heH : H.source = {z : ℂ | 1 < ‖z‖} := Set.ext fun _ => hH.toExterior.source_iff
  have inj : InjOn (fun z : ℂ => z * regularPart H z⁻¹) {z : ℂ | 1 < ‖z‖} := by
    intro z hz' y hy' hzy
    exact H.injOn (hH.toExterior.source_iff.mpr hz') (hH.toExterior.source_iff.mpr hy')
      ((he hz').symm.trans (hzy.trans (he hy')))
  have heq : (fun z : ℂ => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖} =
      (fun z : ℂ => z * regularPart H z⁻¹) '' {z : ℂ | 1 < ‖z‖} := by
    rw [ho, he.image_eq, ← heH, H.image_source_eq_target, hH.target]
  have avoid : (0 : ℂ) ∉ (fun z : ℂ => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖} := by
    rw [ho]
    exact fun h0 => h0 hz
  obtain ⟨er,ec⟩ := normalized_exterior_unique ha (hb.analyticOnNhd isOpen_ball) hi inj
    avoid heq pos posB hnA hN
  exact ⟨φ,hφ,hr.congr_right er,hc.congr_right (ec.trans he)⟩

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
