module

public import ANNS.ChapterIII.PerezExteriorRecover
public import ANNS.ChapterIII.PerezInverseDisk

/-! # ANNS III.3.23(i). The exterior limit covers the filled exterior

A disk in the complement of L that meets the limit image is covered by
that image after shrinking. The reciprocal inverse limits are strictly
inside the disk by the maximum principle. The regular parts then give
preimages. This rules out any relative frontier in the exterior.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {h : ℕ → OpenPartialHomeomorph ℂ ℂ} {A : ℂ → ℂ}

theorem exterior_no_frontier (ht : Tendsto K atTop (𝓝 L))
    (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (ha : AnalyticOnNhd ℂ A (ball 0 1)) (hn : A 0 ≠ 0)
    (hr : TendstoLocallyUniformlyOn (fun i => regularPart (h i)) A atTop (ball 0 1))
    (hi : ∀ (z : ℂ), 1 < ‖z‖ → ∀ y : ℕ → ℂ, Tendsto y atTop (𝓝 (z * A z⁻¹)) →
      Tendsto (fun i => (h i).symm (y i)) atTop (𝓝 z))
    {x : ℂ} (hx : x ∉ L)
    (hc : x ∈ closure ((fun z : ℂ => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖})) :
    x ∈ interior ((fun z : ℂ => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖}) := by
  obtain ⟨r,B,φ,rp,hφ,hdom,hB,hbd,hlim⟩ := inverse_disk_montel ht hh hx
  obtain ⟨w,hw,z,hz,rfl⟩ := mem_closure_iff.mp hc (ball x r) isOpen_ball (mem_ball_self rp)
  have hne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (show 1 < ‖z‖ from hz))
  have hval : B (z * A z⁻¹) = z⁻¹ := by
    have hi' := (hi z hz (fun _ => z * A z⁻¹) tendsto_const_nhds).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique (hlim.tendsto_at hw) (hi'.inv₀ hne)
  have hw' : ‖B (z * A z⁻¹)‖ < 1 := by
    rw [hval,norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hx' := disk_strict hB hbd hw hw'
  have he : ∀ᶠ y in 𝓝 x, ‖B y‖ < 1 :=
    (hB x (mem_ball_self rp)).continuousAt.norm.tendsto.eventually (gt_mem_nhds hx')
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ball_mem_nhds x rp,he] with y hy hy'
  exact recover_preimage hh ha hn hr hφ (fun i => hdom i hy) (hlim.tendsto_at hy) hy'

private theorem interior_spreads {U D : Set ℂ} (hd : IsPreconnected D)
    (hne : (D ∩ U).Nonempty) (h : D ∩ closure U ⊆ interior U) :
    D ⊆ U := by
  intro y hy
  by_contra hn
  have hs : D ⊆ interior U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases hc : x ∈ closure U
    · exact Or.inl (h ⟨hx,hc⟩)
    · exact Or.inr hc
  obtain ⟨x,hx,hx'⟩ := hne
  have hm : y ∈ (closure U)ᶜ := fun hc => hn (interior_subset (h ⟨hy,hc⟩))
  obtain ⟨z,_,hz,hz'⟩ := hd _ _ isOpen_interior isClosed_closure.isOpen_compl hs
    ⟨x,hx,h ⟨hx,subset_closure hx'⟩⟩ ⟨y,hy,hm⟩
  exact hz' (subset_closure (interior_subset hz))

theorem exterior_onto (ht : Tendsto K atTop (𝓝 L))
    (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (ha : AnalyticOnNhd ℂ A (ball 0 1)) (hn : A 0 ≠ 0)
    (hr : TendstoLocallyUniformlyOn (fun i => regularPart (h i)) A atTop (ball 0 1))
    (hm : MapsTo (fun z : ℂ => z * A z⁻¹) {z : ℂ | 1 < ‖z‖} (fill (L : Set ℂ))ᶜ)
    (hi : ∀ (z : ℂ), 1 < ‖z‖ → ∀ y : ℕ → ℂ, Tendsto y atTop (𝓝 (z * A z⁻¹)) →
      Tendsto (fun i => (h i).symm (y i)) atTop (𝓝 z)) :
    (fun z : ℂ => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖} = (fill (L : Set ℂ))ᶜ := by
  refine Set.Subset.antisymm hm.image_subset ?_
  let f := fun z : ℂ => z * A z⁻¹
  have hz : (2 : ℂ) ∈ {z : ℂ | 1 < ‖z‖} := by simp
  have hx : f 2 ∈ (fill (L : Set ℂ))ᶜ := hm hz
  intro y hy
  have hm' : y ∈ connectedComponentIn (L : Set ℂ)ᶜ (f 2) := by
    rw [common_exterior L.isCompact.isBounded hx hy]
    exact mem_connectedComponentIn (outside_fill_iff.mp hy).1
  refine interior_spreads isPreconnected_connectedComponentIn
    ⟨f 2,mem_connectedComponentIn (outside_fill_iff.mp hx).1,mem_image_of_mem _ hz⟩ ?_ hm'
  rintro x ⟨h1,h2⟩
  exact exterior_no_frontier ht hh ha hn hr hi (connectedComponentIn_subset _ _ h1) h2

theorem exterior_subsequence_onto {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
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
      (fun z : ℂ => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖} = (fill (L : Set ℂ))ᶜ ∧
      ∀ (z : ℂ), 1 < ‖z‖ → ∀ y : ℕ → ℂ, Tendsto y atTop (𝓝 (z * A z⁻¹)) →
        Tendsto (fun i => (h (φ i)).symm (y i)) atTop (𝓝 z) := by
  obtain ⟨A,φ,hφ,ha,hlo,hup,hr,hf,hi,hc,hm,hinv⟩ :=
    exterior_subsequence ht hh hk hs hd hl
  have hn : A 0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < d / 4) hlo)
  refine ⟨A,φ,hφ,ha,hlo,hup,hr,hf,hi,hc,?_,hinv⟩
  exact exterior_onto (h := h ∘ φ) (ht.comp hφ.tendsto_atTop)
    (fun i => hh (φ i)) ha hn hr hm hinv

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
