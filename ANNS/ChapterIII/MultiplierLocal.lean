module

public import ANNS.ChapterIII.LogWeight
public import ANNS.ChapterIII.AtlasSheaf

/-! # ANNS III.2.133. The weighted condition depends only on the germ -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {φ ψ : X → EReal} {f g : X → ℂ} {x : X} {U V : Opens X}

/-- Local integrability in the normalization |f|² exp(−φ). -/
def Near (μ : Measure X) (φ : X → EReal) (f : X → ℂ) (x : X) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ (∫⁻ y in (U : Set X), density f φ y ∂μ) < ⊤

omit [BorelSpace X] in
theorem near_iff :
    Near μ φ f x ↔ ∃ s ∈ 𝓝 x, (∫⁻ y in s, density f φ y ∂μ) < ⊤ := by
  constructor
  · rintro ⟨W,hx,h⟩
    exact ⟨W,W.isOpen.mem_nhds hx,h⟩
  · rintro ⟨s,hs,h⟩
    obtain ⟨t,ht,ho,hx⟩ := mem_nhds_iff.mp hs
    exact ⟨⟨t,ho⟩,hx,lt_of_le_of_lt (lintegral_mono_set ht) h⟩

omit [BorelSpace X] in
theorem Near.eventually (h : Near μ φ f x) : ∀ᶠ y in 𝓝 x, Near μ φ f y := by
  obtain ⟨W,hx,hw⟩ := h
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  exact ⟨W,hy,hw⟩

theorem Near.dominate {C : ℝ} (h : Near μ φ f x)
    (he : ∀ᶠ y in 𝓝 x, density g ψ y ≤ ENNReal.ofReal C * density f φ y) :
    Near μ ψ g x := by
  obtain ⟨W,hx,hw⟩ := h
  obtain ⟨s,hs,ho,hu⟩ := mem_nhds_iff.mp (he.and (W.isOpen.mem_nhds hx))
  refine ⟨⟨s,ho⟩,hu,finite_domination (C := C)
    (lt_of_le_of_lt (lintegral_mono_set (show s ⊆ W from fun _ hz ↦ (hs hz).2)) hw) ?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  exact (hs hz).1

theorem Near.congr (h : Near μ φ f x) (e : f =ᶠ[𝓝 x] g) : Near μ φ g x := by
  apply h.dominate (C := 1)
  filter_upwards [e] with z hz
  simp only [density,hz,ENNReal.ofReal_one,one_mul,le_refl]

omit [BorelSpace X] in
theorem near_zero : Near μ φ 0 x := by
  refine ⟨⊤,trivial,?_⟩
  simp [density]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
