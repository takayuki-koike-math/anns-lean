module

public import ANNS.ChapterIII.PerezInfinityConvergence
public import ANNS.ChapterIII.PerezFullSequence

/-! # ANNS III.3.23(i). Normalized exterior maps and their inverses -/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {h : ℕ → OpenPartialHomeomorph ℂ ℂ} {H : OpenPartialHomeomorph ℂ ℂ} {d M : ℝ}

/-- ANNS Lemma III.3.23(i), in the finite chart and the reciprocal chart
at infinity. The last two conclusions give a common chart of explicit radius
and convergence there, including the origin of this chart. The hypothesis
about dynamics in the notes is only needed in part (ii). -/
theorem lemma_3_23_i
    (ht : Tendsto K atTop (𝓝 L)) (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hl : ∀ i, d ≤ Metric.diam (K i : Set ℂ))
    (hH : ExteriorHolomorphic (fill (L : Set ℂ)) H)
    (hn : ∀ i, regularPart (h i) 0 = (‖regularPart (h i) 0‖ : ℂ))
    (hN : regularPart H 0 = (‖regularPart H 0‖ : ℂ)) :
    TendstoLocallyUniformlyOn (fun i z => h i z) H atTop {z : ℂ | 1 < ‖z‖} ∧
    (∀ x ∈ (fill (L : Set ℂ))ᶜ, ∃ r > 0, ∀ᶠ i in atTop, ball x r ⊆ (h i).target) ∧
    TendstoLocallyUniformlyOn (fun i y => (h i).symm y) H.symm atTop (fill (L : Set ℂ))ᶜ ∧
    (0 < (M + 1)⁻¹ ∧ ∀ t ∈ ball (0 : ℂ) (M + 1)⁻¹, t ≠ 0 →
      t⁻¹ ∈ H.target ∧ ∀ i, t⁻¹ ∈ (h i).target) ∧
    TendstoLocallyUniformlyOn (fun i => inverted (h i).symm) (inverted H.symm)
      atTop (ball 0 (M + 1)⁻¹) := by
  have hm : 0 ≤ M := by
    simpa using mem_closedBall.mp (hs 0 (hk 0))
  have hR : 0 < M + 1 := by positivity
  have sub : closedBall (0 : ℂ) M ⊆ ball 0 (M + 1) :=
    closedBall_subset_ball (by linarith)
  have hL : (L : Set ℂ) ⊆ closedBall 0 M :=
    (NonemptyCompacts.isClosed_subsets_of_isClosed isClosed_closedBall).mem_of_tendsto ht
      (Eventually.of_forall hs)
  have hV := (fill_subset_closedBall hL hm).trans sub
  have h0 : (0 : ℂ) ∈ fill (L : Set ℂ) := by
    have e : {(0 : ℂ)} ⊆ (L : Set ℂ) :=
      (NonemptyCompacts.isClosed_supersets {(0 : ℂ)}).mem_of_tendsto ht
        (Eventually.of_forall (fun i => singleton_subset_iff.mpr (hk i)))
    exact subset_fill (e rfl)
  have hS := fun i => (hs i).trans sub
  have he := (normalized_exterior_convergence ht hh hk hs hd hl hH hn hN).2
  obtain ⟨hu,hc⟩ := normalized_inverse_convergence hh hH he
  have hi := inverse_chart_convergence hR hh hk hS hH h0 hV hc
  rw [hH.target] at hu hc
  refine ⟨he,hu,hc,⟨inv_pos.mpr hR,?_⟩,hi⟩
  intro t ht' nt
  exact ⟨(inverse_chart_bound hH h0 hR hV ht').1 nt,
    fun i => (inverse_chart_bound (hh i) (hk i) hR (hS i) ht').1 nt⟩

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
