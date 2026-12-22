module

public import ANNSUedaBridge.PerezCommonAnnulus

/-! # ANNS III.3.23(ii). Common analytic continuations and rotation numbers -/

@[expose] public section
noncomputable section
open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {A F : ℕ → OpenPartialHomeomorph ℂ ℂ} {H f : OpenPartialHomeomorph ℂ ℂ}
    {d M : ℝ} {W V : Set ℂ}

/-- Lemma III.3.23(ii). For normalized charts and the maps of III.3.20,
the holomorphic representatives extend on one common annulus and converge
locally uniformly there. Their rotation numbers converge in ℝ/ℤ. -/
theorem lemma_3_23_ii
    (ht : Tendsto K atTop (𝓝 L)) (hh : ∀ i, ExteriorHolomorphic (K i) (A i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hb : ∀ i, d ≤ Metric.diam (K i : Set ℂ))
    (hH : ExteriorHolomorphic (fill (L : Set ℂ)) H)
    (hn : ∀ i, regularPart (A i) 0 = (‖regularPart (A i) 0‖ : ℂ))
    (hN : regularPart H 0 = (‖regularPart H 0‖ : ℂ))
    (ho : IsOpen W) (hv : (fill (L : Set ℂ)) ⊆ W) (hw : W ⊆ f.source) (hf : AnalyticOnNhd ℂ f W)
    (he : f '' (fill (L : Set ℂ)) = (fill (L : Set ℂ)))
    (hl : ∀ᶠ i in atTop, (K i : Set ℂ) ⊆ W ∧ W ⊆ (F i).source ∧
      AnalyticOnNhd ℂ (F i) W ∧ F i '' (K i : Set ℂ) = (K i : Set ℂ))
    (hc : TendstoLocallyUniformlyOn (fun i z => F i z) f atTop W)
    {P : ℕ → CirclePair} {p : CirclePair}
    (hp : p.Represents f H) (hP : ∀ᶠ i in atTop, (P i).Represents (F i) (A i)) :
    CommonAnnulus F A f H P p := by
  obtain ⟨a,_,c,_⟩ := lemma_3_23_i ht hh hk hs hd hb hH hn hN
  rw [← hH.target] at c
  exact common_annulus_of_charts hh hk hs hH a c ho hv hw hf he hl hc hp hP

/-- The representatives in part (ii) can be constructed from the
geometric data. No uniform width for the germs is an input. -/
theorem common_annulus_exists
    (ht : Tendsto K atTop (𝓝 L)) (hh : ∀ i, ExteriorHolomorphic (K i) (A i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hb : ∀ i, d ≤ Metric.diam (K i : Set ℂ))
    (hH : ExteriorHolomorphic (fill (L : Set ℂ)) H)
    (hn : ∀ i, regularPart (A i) 0 = (‖regularPart (A i) 0‖ : ℂ))
    (hN : regularPart H 0 = (‖regularPart H 0‖ : ℂ))
    (ho : IsOpen W) (hv : (fill (L : Set ℂ)) ⊆ W) (hw : W ⊆ f.source) (hf : AnalyticOnNhd ℂ f W)
    (he : f '' (fill (L : Set ℂ)) = (fill (L : Set ℂ)))
    (hl : ∀ᶠ i in atTop, (K i : Set ℂ) ⊆ W ∧ W ⊆ (F i).source ∧
      AnalyticOnNhd ℂ (F i) W ∧ F i '' (K i : Set ℂ) = (K i : Set ℂ))
    (hc : TendstoLocallyUniformlyOn (fun i z => F i z) f atTop W)
    : ∃ (P : ℕ → CirclePair) (p : CirclePair), p.Represents f H ∧
      (∀ᶠ i in atTop, (P i).Represents (F i) (A i)) ∧ CommonAnnulus F A f H P p := by
  have hm : 0 ≤ M := by simpa using mem_closedBall.mp (hs 0 (hk 0))
  have hL : (L : Set ℂ) ⊆ closedBall 0 M :=
    (NonemptyCompacts.isClosed_subsets_of_isClosed isClosed_closedBall).mem_of_tendsto ht
      (Eventually.of_forall hs)
  have hK := (isCompact_closedBall _ _).of_isClosed_subset
    (fill_closed L.isCompact.isClosed) (fill_subset_closedBall hL hm)
  obtain ⟨p,hp⟩ := CirclePair.of_exterior hH hK (L.nonempty.mono subset_fill) ho hv hw hf he
  have ex (i : ℕ) : ∃ q : CirclePair,
      (∃ b : CirclePair, b.Represents (F i) (A i)) → q.Represents (F i) (A i) := by
    by_cases e : ∃ b : CirclePair, b.Represents (F i) (A i)
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨p, fun a => (e a).elim⟩
  choose P hP using ex
  have hq : ∀ᶠ i in atTop, (P i).Represents (F i) (A i) := by
    filter_upwards [hl] with i h
    exact hP i (CirclePair.of_exterior (hh i) (K i).isCompact (K i).nonempty
      ho h.1 h.2.1 h.2.2.1 h.2.2.2)
  exact ⟨P,p,hp,hq,lemma_3_23_ii ht hh hk hs hd hb hH hn hN ho hv hw hf he hl hc hp hq⟩

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
