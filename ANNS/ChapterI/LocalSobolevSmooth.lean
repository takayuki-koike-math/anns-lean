module

public import ANNS.ChapterI.LocalSmoothCutoff
public import ANNS.ChapterI.SmoothAEGluing

/-! # One smooth representative from all compact local Sobolev bounds

This reusable implication keeps the actual localized L2 class tied to f.
It is used after proving the bounds for a concrete weak differential equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory TemperedDistribution Topology
open scoped SchwartzMap ContDiff BoundedContinuousFunction

namespace ANNS.LocalFourierCutoff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem smooth_near_of_all_localizations {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → F} (hf : LocalLp.On f 2 volume Ω)
    (hall : ∀ (a : 𝓢(E,ℂ)) (hc : HasCompactSupport (a : E → ℂ))
      (hs : tsupport (a : E → ℂ) ⊆ Ω) (m : ℕ),
      MemSobolev (m : ℝ) 2 (localize hf a hc hs : 𝓢'(E,F)))
    {x : E} (hx : x ∈ Ω) :
    ∃ U : Set E,IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ∃ v : E → F,ContDiff ℝ ∞ v ∧ v=ᵐ[volume.restrict U] f := by
  obtain ⟨a,hc,hs,h1⟩ := CompactSchwartzCutoffs.exists_cutoff isCompact_singleton hΩ
    (singleton_subset_iff.mpr hx)
  have h1x : ∀ᶠ y in 𝓝 x,a y=1 := by simpa using h1
  obtain ⟨U,hUsub,hU,hxU⟩ := mem_nhds_iff.mp h1x
  obtain ⟨v,hvs,hve⟩ := FourierRegularity.lp_all_sobolev_smooth_representative
    (localize hf a hc hs) (hall a hc hs)
  refine ⟨U ∩ Ω,hU.inter hΩ,⟨hxU,hx⟩,inter_subset_right,(v : E → F),hvs,?_⟩
  filter_upwards [ae_restrict_of_ae hve,ae_restrict_of_ae (localize_coe hf a hc hs),
    ae_restrict_mem (hU.inter hΩ).measurableSet] with y hy hl hyU
  rw [hy,hl,hUsub hyU.1,one_smul]

theorem smooth_of_all_localizations {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → F} (hf : LocalLp.On f 2 volume Ω)
    (hall : ∀ (a : 𝓢(E,ℂ)) (hc : HasCompactSupport (a : E → ℂ))
      (hs : tsupport (a : E → ℂ) ⊆ Ω) (m : ℕ),
      MemSobolev (m : ℝ) 2 (localize hf a hc hs : 𝓢'(E,F))) :
    ∃ v : E → F,ContDiffOn ℝ ∞ v Ω ∧ v=ᵐ[volume.restrict Ω] f :=
  SmoothAEGluing.exists_smooth_of_local (fun _ hx ↦ smooth_near_of_all_localizations hΩ hf hall hx)

end ANNS.LocalFourierCutoff
