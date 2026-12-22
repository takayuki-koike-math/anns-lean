module

public import ANNS.ChapterIII.UniformPole

/-! # ANNS III.2.176. The omitted value for a simple divergent end. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

namespace Pole

variable {p : X} (P : Pole A p F)

variable [T1Space X]

include P in
theorem open_at (b₁ : A.Pure 1) (hi : InjOn F {p}ᶜ) (hx : x ≠ p) :
    𝓝 (F x) ≤ Filter.map F (𝓝 x) := by
  let d := chart b₁ x
  have hm := TranslationCurve.center b₁ x
  have ho : IsOpen (d.target ∩ d.symm ⁻¹' {p}ᶜ) :=
    d.symm.isOpen_inter_preimage isClosed_singleton.isOpen_compl
  have hh : AnalyticOnNhd ℂ (F ∘ d.symm) (d.target ∩ d.symm ⁻¹' {p}ᶜ) := by
    intro z hz
    have h := (good_chart_iff (d.map_target hz.1)).mp (P.good _ hz.2)
    rwa [d.right_inv hz.1] at h
  have ha : InjOn (F ∘ d.symm) (d.target ∩ d.symm ⁻¹' {p}ᶜ) :=
    fun _ hz _ hw h => d.symm.injOn hz.1 hw.1 (hi hz.2 hw.2 h)
  have en := open_map ho hh ha ⟨d.map_source hm,show d.symm (d x) ≠ p by rwa [d.left_inv hm]⟩
  rw [Function.comp_apply,d.left_inv hm,← Filter.map_map] at en
  exact en.trans (Filter.map_mono (d.tendsto_symm hm))

omit [T1Space X] in
theorem large_preimage (hr : 0 < r) (ht : closedBall (0:ℂ) r ⊆ P.t.target)
    (hz : r⁻¹ < ‖z‖) :
    P.t.symm z⁻¹ ∈ P.t.symm '' closedBall (0:ℂ) r ∧
    P.t.symm z⁻¹ ≠ p ∧ F (P.t.symm z⁻¹) = z := by
  have hn := (inv_pos.mpr hr).trans hz
  have hh : z⁻¹ ∈ closedBall (0:ℂ) r := by
    rw [mem_closedBall,dist_zero_right,norm_inv]
    exact (inv_lt_comm₀ hn hr).mpr hz |>.le
  have h : P.t.symm z⁻¹ ≠ p := by
    intro e
    exact inv_ne_zero (norm_pos_iff.mp hn) (((P.t.right_inv (ht hh)).symm.trans
      (congrArg P.t e)).trans P.center)
  refine ⟨mem_image_of_mem _ hh,h,?_⟩
  rw [P.reciprocal _ (P.t.map_target (ht hh)) h,P.t.right_inv (ht hh),inv_inv]

include P in
theorem omit_value (b₁ : A.Pure 1) (hn : ¬CompactSpace X) (hi : InjOn F {p}ᶜ) :
    ∃ w : ℂ, w ∉ F '' {p}ᶜ := by
  by_contra! he
  choose g hg hg' using show ∀ z : ℂ,∃ x, x ≠ p ∧ F x = z from he
  have hl (x : X) (h : x ≠ p) : g (F x) = x := hi (hg _) h (hg' _)
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply Tendsto.mono_left _ (show 𝓝 z ≤ Filter.map F (𝓝 (g z)) from
      by simpa only [hg'] using P.open_at b₁ hi (hg z))
    rw [tendsto_map'_iff]
    exact tendsto_id.congr' ((isOpen_ne.eventually_mem (hg z)).mono fun _ hx => (hl _ hx).symm)
  obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (P.t.open_target.mem_nhds P.zero_mem)
  apply hn
  apply isCompact_univ_iff.mp
  have hk := ((isCompact_closedBall (0:ℂ) r).image_of_continuousOn
      (P.t.continuousOn_symm.mono ht)).union
    ((isCompact_closedBall (0:ℂ) r⁻¹).image hc)
  suffices univ ⊆ P.t.symm '' closedBall (0:ℂ) r ∪ g '' closedBall (0:ℂ) r⁻¹ from
    (eq_univ_of_univ_subset this) ▸ hk
  intro x _
  by_cases h : x = p
  · subst x
    exact .inl ⟨_,by simpa [P.center] using hr.le,P.t.left_inv P.mem⟩
  rcases le_or_gt ‖F x‖ r⁻¹ with hu|hu
  · exact .inr ⟨F x,by simpa [mem_closedBall] using hu,hl _ h⟩
  obtain ⟨hm,he,hf⟩ := P.large_preimage hr ht hu
  exact .inl (hi he h hf ▸ hm)

include P in
theorem classify [SimplyConnectedSpace X] (b₁ : A.Pure 1)
    (hn : ¬CompactSpace X) (hi : InjOn F {p}ᶜ) :
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo diskAtlas) := by
  obtain ⟨w,hw⟩ := P.omit_value b₁ hn hi
  exact plane_or_disk b₁ (P.shifted_regular hw) (shifted_inj hw hi)

end Pole

end ANNS.ChapterIII.Uniformization
