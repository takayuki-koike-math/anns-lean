module

public import ANNS.ChapterIII.PerezInverseUniform
public import ANNS.ChapterIII.PerezInfinityBound
public import ANNS.ChapterIII.RiemannMapInverse

/-! # ANNS III.3.23 and (265). The exterior chart produced by a subsequence

No limiting chart or common choice of phase is needed. At infinity the
leading coefficient controls the forward map and the common growth bound
controls its inverse.
-/

@[expose] public section
noncomputable section
open Function Set Metric Filter TopologicalSpace Bornology
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

private theorem chart_infinity {A : ℂ → ℂ} (ha : ContinuousAt A 0) (hp : 0 < ‖A 0‖) :
    Tendsto (fun z : ℂ => z * A z⁻¹) (cobounded ℂ) (cobounded ℂ) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (cobounded ℂ) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr tendsto_id
  have hlim : Tendsto (fun z : ℂ => ‖A z⁻¹‖) (cobounded ℂ) (𝓝 ‖A 0‖) :=
    (ha.tendsto.comp tendsto_inv₀_cobounded).norm
  apply tendsto_norm_atTop_iff_cobounded.mp
  simpa only [norm_mul] using hn.atTop_mul_pos hp hlim

private theorem inverse_chart_infinity {f g : ℂ → ℂ} {V : Set ℂ} {R : ℝ}
    (hr : 0 < R) (hs : V ⊆ closedBall 0 R)
    (hb : ∀ x : ℂ, 1 < ‖x‖ → ‖f x‖ ≤ R * ‖x‖)
    (hg : MapsTo g Vᶜ {x : ℂ | 1 < ‖x‖}) (hi : RightInvOn g f Vᶜ) :
    Tendsto g (cobounded ℂ) (cobounded ℂ) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (cobounded ℂ) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr tendsto_id
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply Filter.tendsto_atTop.mpr
  intro C
  filter_upwards [hn.eventually (eventually_gt_atTop R),
    hn.eventually (eventually_ge_atTop (R * C))] with y hy hC
  have hm : y ∈ Vᶜ := by
    intro hv
    exact hy.not_ge (mem_closedBall_zero_iff.mp (hs hv))
  have h := hb (g y) (hg hm)
  rw [hi hm] at h
  exact le_of_mul_le_mul_left (hC.trans h) hr

/-- An exterior chart of the filled Hausdorff limit, together with a
subsequence converging in both directions on the open finite charts. -/
theorem exterior_chart_limit {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {h : ℕ → OpenPartialHomeomorph ℂ ℂ} {d M : ℝ}
    (ht : Tendsto K atTop (𝓝 L)) (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hl : ∀ i, d ≤ Metric.diam (K i : Set ℂ)) :
    ∃ (φ : ℕ → ℕ) (H : OpenPartialHomeomorph ℂ ℂ), StrictMono φ ∧
      ExteriorHolomorphic (fill (L : Set ℂ)) H ∧
      TendstoLocallyUniformlyOn (fun i z => h (φ i) z) H atTop {z : ℂ | 1 < ‖z‖} ∧
      TendstoLocallyUniformlyOn (fun i y => (h (φ i)).symm y) H.symm atTop H.target := by
  obtain ⟨A,φ,hφ,ha,hlo,_,_,hf,hi,hc,ho,_⟩ :=
    exterior_subsequence_onto ht hh hk hs hd hl
  obtain ⟨_,g,hg,hr,hg',hu⟩ := exterior_inverse_locally_uniform
    (h := h ∘ φ) (K := K ∘ φ) (fun i => hh (φ i)) hf hi hc ho
  let D := {z : ℂ | 1 < ‖z‖}
  let V := fill (L : Set ℂ)
  let f := fun z : ℂ => z * A z⁻¹
  have od : IsOpen D := isOpen_lt continuous_const continuous_norm
  have ov : IsOpen Vᶜ := (fill_closed L.isCompact.isClosed).isOpen_compl
  have ag : AnalyticOnNhd ℂ g Vᶜ := by
    intro y hy
    have a := Uniformization.analytic_inverse od hf hi hg' (hg hy)
    rw [show g y * A (g y)⁻¹ = y from hr hy] at a
    exact a
  let H : OpenPartialHomeomorph ℂ ℂ := {
    toFun := f
    invFun := g
    source := D
    target := Vᶜ
    map_source' := fun z hz => ho ▸ mem_image_of_mem f hz
    map_target' := hg
    left_inv' := fun _ hz => hg' hz
    right_inv' := fun _ hz => hr hz
    open_source := od
    open_target := ov
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := ag.continuousOn }
  have hm : 0 ≤ M := by simpa using mem_closedBall.mp (hs 0 (hk 0))
  have hL : (L : Set ℂ) ⊆ closedBall 0 M :=
    (NonemptyCompacts.isClosed_subsets_of_isClosed isClosed_closedBall).mem_of_tendsto ht
      (Eventually.of_forall hs)
  have hV : V ⊆ closedBall 0 (M + 1) :=
    (fill_subset_closedBall hL hm).trans (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one))
  have grow (z : ℂ) (hz : 1 < ‖z‖) : ‖f z‖ ≤ (M + 1) * ‖z‖ := by
    apply le_of_tendsto (hc.tendsto_at hz).norm
    apply Eventually.of_forall
    intro i
    exact ((hh (φ i)).growth (hk (φ i)) ((hs (φ i)).trans
      (closedBall_subset_ball (lt_add_of_pos_right M zero_lt_one)))).2.2 z hz
  have inf := chart_infinity (ha 0 (mem_ball_self zero_lt_one)).continuousAt
    (lt_of_lt_of_le (by positivity : 0 < d / 4) hlo)
  have iinf := inverse_chart_infinity (by positivity : 0 < M + 1) hV grow hg hr
  refine ⟨φ,H,hφ,⟨⟨?_,rfl,inf,iinf⟩,hf,ag⟩,hc,hu⟩
  ext z
  change (1 < ‖z‖) ↔ z ∉ closedBall (0 : ℂ) 1
  rw [mem_closedBall,dist_zero_right,not_le]

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
