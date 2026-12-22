module

public import ANNS.ChapterIII.PerezNormalizedLimit

/-! # ANNS III.3.23(i). Full sequence of normalized exterior maps -/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

private theorem local_of_subseq {u : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {D : Set ℂ}
    (ho : IsOpen D)
    (hs : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ,
      TendstoLocallyUniformlyOn (fun n => u (φ (ψ n))) f atTop D) :
    TendstoLocallyUniformlyOn u f atTop D := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr
  intro C hC hc
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨ψ,hψ⟩ := hs φ hφ
  have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hψ C hC hc
  obtain ⟨n,hgood⟩ := (Metric.tendstoUniformlyOn_iff.mp h ε hε).exists
  exact hbad (ψ n) hgood

variable {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {h : ℕ → OpenPartialHomeomorph ℂ ℂ} {H : OpenPartialHomeomorph ℂ ℂ} {d M : ℝ}

/-- Local uniform convergence holds for the entire sequence, including the
regularized maps in the chart at infinity. -/
theorem normalized_exterior_convergence
    (ht : Tendsto K atTop (𝓝 L)) (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hl : ∀ i, d ≤ Metric.diam (K i : Set ℂ))
    (hH : ExteriorHolomorphic (fill (L : Set ℂ)) H)
    (hn : ∀ i, regularPart (h i) 0 = (‖regularPart (h i) 0‖ : ℂ))
    (hN : regularPart H 0 = (‖regularPart H 0‖ : ℂ)) :
    TendstoLocallyUniformlyOn (fun i => regularPart (h i)) (regularPart H)
      atTop (ball 0 1) ∧
    TendstoLocallyUniformlyOn (fun i z => h i z) H atTop {z : ℂ | 1 < ‖z‖} := by
  have sub (φ : ℕ → ℕ) (hφ : StrictMono φ) :=
    normalized_exterior_subsequence (h := h ∘ φ)
      (ht.comp hφ.tendsto_atTop) (fun i => hh (φ i)) (fun i => hk (φ i))
      (fun i => hs (φ i)) hd (fun i => hl (φ i)) hH (fun i => hn (φ i)) hN
  constructor
  · apply local_of_subseq isOpen_ball
    intro φ hφ
    obtain ⟨ψ,_,hr,_⟩ := sub φ hφ
    exact ⟨ψ,hr⟩
  · apply local_of_subseq (isOpen_lt continuous_const continuous_norm)
    intro φ hφ
    obtain ⟨ψ,_,_,he⟩ := sub φ hφ
    exact ⟨ψ,he⟩

/-- The inverse on finite points is the prescribed inverse. Every point in its
domain has a neighbourhood eventually contained in all image domains. -/
theorem normalized_inverse_convergence
    (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hH : ExteriorHolomorphic (fill (L : Set ℂ)) H)
    (ht : TendstoLocallyUniformlyOn (fun i z => h i z) H atTop {z : ℂ | 1 < ‖z‖}) :
    (∀ x ∈ H.target, ∃ r > 0, ∀ᶠ i in atTop, ball x r ⊆ (h i).target) ∧
    TendstoLocallyUniformlyOn (fun i y => (h i).symm y) H.symm atTop H.target := by
  have he : H.source = {z : ℂ | 1 < ‖z‖} := Set.ext fun _ => hH.toExterior.source_iff
  rw [← he] at ht
  obtain ⟨hd,g,hg,hr,_,hc⟩ := exterior_inverse_locally_uniform hh
    (he ▸ hH.regular) (he ▸ H.injOn) (he ▸ ht)
    (show H '' {z : ℂ | 1 < ‖z‖} = H.target by rw [← he,H.image_source_eq_target])
  refine ⟨hd,hc.congr_right ?_⟩
  intro y hy
  exact H.injOn (hH.toExterior.source_iff.mpr (hg hy)) (H.map_target hy)
    ((hr hy).trans (H.right_inv hy).symm)

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
