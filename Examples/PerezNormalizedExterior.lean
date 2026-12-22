import ANNS.ChapterIII.PerezCommonComposition

open Function Set Metric Filter TopologicalSpace
open scoped Topology
open ANNS.ChapterIII.Dynamics.Perez ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {h : ℕ → OpenPartialHomeomorph ℂ ℂ} {H : OpenPartialHomeomorph ℂ ℂ} {d M : ℝ}

-- In the finite chart the limit is the given exterior map.
example
    (ht : Tendsto K atTop (𝓝 L)) (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hl : ∀ i, d ≤ Metric.diam (K i : Set ℂ))
    (hH : ExteriorHolomorphic (fill (L : Set ℂ)) H)
    (hn : ∀ i, regularPart (h i) 0 = (‖regularPart (h i) 0‖ : ℂ))
    (hN : regularPart H 0 = (‖regularPart H 0‖ : ℂ)) :
    TendstoLocallyUniformlyOn (fun i z => h i z) H atTop {z : ℂ | 1 < ‖z‖} :=
  (lemma_3_23_i ht hh hk hs hd hl hH hn hN).1

-- Compact convergence on finite points of the filled exterior.
example
    (ht : Tendsto K atTop (𝓝 L)) (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hl : ∀ i, d ≤ Metric.diam (K i : Set ℂ))
    (hH : ExteriorHolomorphic (fill (L : Set ℂ)) H)
    (hn : ∀ i, regularPart (h i) 0 = (‖regularPart (h i) 0‖ : ℂ))
    (hN : regularPart H 0 = (‖regularPart H 0‖ : ℂ))
    {C : Set ℂ} (hc : IsCompact C) (hC : C ⊆ (fill (L : Set ℂ))ᶜ) :
    TendstoUniformlyOn (fun i y => (h i).symm y) H.symm atTop C :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact (fill_closed L.isCompact.isClosed).isOpen_compl).mp
    (lemma_3_23_i ht hh hk hs hd hl hH hn hN).2.2.1 C hC hc

-- Reciprocal coordinates include zero, which represents infinity in both charts.
example
    (ht : Tendsto K atTop (𝓝 L)) (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hl : ∀ i, d ≤ Metric.diam (K i : Set ℂ))
    (hH : ExteriorHolomorphic (fill (L : Set ℂ)) H)
    (hn : ∀ i, regularPart (h i) 0 = (‖regularPart (h i) 0‖ : ℂ))
    (hN : regularPart H 0 = (‖regularPart H 0‖ : ℂ)) :
    ∃ r : ℝ, 0 < r ∧ TendstoLocallyUniformlyOn (fun i => inverted (h i).symm)
      (inverted H.symm) atTop (ball 0 r) := by
  obtain ⟨_,_,_,⟨hr,_⟩,hi⟩ := lemma_3_23_i ht hh hk hs hd hl hH hn hN
  exact ⟨_,hr,hi⟩

#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.fill_subset_closedBall
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.inverse_chart_bound
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.inverse_chart_convergence
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.lemma_3_23_i
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.normalized_disk_unique
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.normalized_exterior_convergence
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.normalized_exterior_subsequence
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.normalized_exterior_unique
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.normalized_inverse_convergence
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.inverse_gap
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.uniform_outer_collar
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.moving_composition
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.common_outer_composition
