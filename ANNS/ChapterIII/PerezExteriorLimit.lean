module

public import ANNS.ChapterIII.PerezAreaTheorem
public import ANNS.ChapterIII.PerezOddAvoid
public import ANNS.ChapterIII.PerezFill

/-! # ANNS III.3.23(i). Exterior limits from a diameter bound

Combine (264) with compactness of the regular parts and stability of local
inverses. The limit takes values in the unbounded complementary component.
Surjectivity onto this component and convergence on a common annulus are
separate assertions.
-/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

theorem exterior_range_unbounded {A : ℂ → ℂ} (ha : ContinuousAt A 0) (hn : A 0 ≠ 0) :
    ¬ Bornology.IsBounded ((fun z : ℂ => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖}) := by
  intro hb
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp hb
  have hc : ContinuousAt (fun t : ℂ => ‖t‖ * R) 0 := continuousAt_id.norm.mul_const R
  have hlt : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ * R < ‖A t‖ :=
    Filter.Tendsto.eventually_lt hc.tendsto ha.norm.tendsto
      (show ‖(0 : ℂ)‖ * R < ‖A 0‖ by simpa using norm_pos_iff.mpr hn)
  have ht : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  have hu : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), ‖t‖ < 1 :=
    mem_nhdsWithin_of_mem_nhds (by simpa [Metric.ball,dist_zero_right] using
      (ball_mem_nhds (0 : ℂ) zero_lt_one))
  obtain ⟨t,hne,hu',he⟩ := (ht.and (hu.and (hlt.filter_mono nhdsWithin_le_nhds))).exists
  have hi : 1 < ‖t⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hne)).mpr hu'
  have hval := mem_ball.mp (hR (mem_image_of_mem (fun z : ℂ => z * A z⁻¹) hi))
  rw [dist_zero_right, inv_inv, norm_mul, norm_inv] at hval
  have hx := mul_lt_mul_of_pos_left hval (norm_pos_iff.mpr hne)
  rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul] at hx
  exact (not_lt.mpr he.le) hx

theorem exterior_subsequence {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {h : ℕ → OpenPartialHomeomorph ℂ ℂ} {d M : ℝ}
    (ht : Tendsto K atTop (𝓝 L)) (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hl : ∀ i, d ≤ Metric.diam (K i : Set ℂ)) :
    ∃ (A : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ AnalyticOnNhd ℂ A (ball 0 1) ∧
      d / 4 ≤ ‖A 0‖ ∧ ‖A 0‖ ≤ M ∧
      TendstoLocallyUniformlyOn (fun i => regularPart (h (φ i))) A atTop (ball 0 1) ∧
      AnalyticOnNhd ℂ (fun z : ℂ => z * A z⁻¹) {z : ℂ | 1 < ‖z‖} ∧
      InjOn (fun z : ℂ => z * A z⁻¹) {z : ℂ | 1 < ‖z‖} ∧
      TendstoLocallyUniformlyOn (fun i z => h (φ i) z)
        (fun z : ℂ => z * A z⁻¹) atTop {z : ℂ | 1 < ‖z‖} ∧
      MapsTo (fun z : ℂ => z * A z⁻¹) {z : ℂ | 1 < ‖z‖} (fill (L : Set ℂ))ᶜ ∧
      ∀ (z : ℂ), 1 < ‖z‖ → ∀ y : ℕ → ℂ, Tendsto y atTop (𝓝 (z * A z⁻¹)) →
        Tendsto (fun i => (h (φ i)).symm (y i)) atTop (𝓝 z) := by
  have hd' : 0 < d / 4 := by positivity
  have hb (i : ℕ) : d / 4 ≤ ‖regularPart (h i) 0‖ :=
    (div_le_div_of_nonneg_right (hl i) (by norm_num : (0 : ℝ) ≤ 4)).trans
      ((hh i).lemma_3_22 (hk i) (hs i) rfl).1
  obtain ⟨A,φ,hφ,ha,hlo,hup,hr,hf,hi,hc⟩ :=
    exterior_montel (K := fun i => (K i : Set ℂ)) hh hk hs hd' hb
  refine ⟨A,φ,hφ,ha,hlo,hup,hr,hf,hi,hc,?_,?_⟩
  · have hL := exterior_limit_avoids (ht.comp (StrictMono.tendsto_atTop hφ))
      (h := h ∘ φ) (fun i => hh (φ i)) hf hi hc
    intro z hz
    refine outside_fill_iff.mpr ⟨hL hz, ?_⟩
    intro hbd
    apply exterior_range_unbounded (ha 0 (mem_ball_self zero_lt_one)).continuousAt
      (norm_pos_iff.mp (hd'.trans_le hlo))
    exact hbd.subset ((exterior_preconnected.image _ hf.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hz) hL.image_subset)
  · intro z hz y hy
    exact exterior_inverse_convergence (K := K ∘ φ) (h := h ∘ φ) hy hz
      (fun i => hh (φ i)) hf hi hc

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
