module

public import ANNS.ChapterI.LocalDbarBootstrap
public import ANNS.ChapterI.SmoothAEGluing

/-! # ANNS Theorem I.8.37: smooth local weak d-bar data give a smooth representative

The proof works in every complex dimension with complete Hilbert-valued data.
All cutoffs, Sobolev gains, Fourier representatives and the final a.e. gluing
are constructed. No elliptic estimate or regularity assertion is an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped SchwartzMap ContDiff BoundedContinuousFunction

namespace ANNS.LocalWeakWirtinger
open WeakWirtinger LocalFourierCutoff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem smooth_representative_near {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {f : Space n → F} (hf : LocalLp.On f 2 volume Ω) (g : Fin n → Space n → F)
    (hg : ∀ j,ContDiffOn ℝ ∞ (g j) Ω) (hw : ∀ j,HasDbarOn Ω f (g j) j)
    {x : Space n} (hx : x ∈ Ω) :
    ∃ U : Set (Space n),IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ∃ v : Space n → F,ContDiff ℝ ∞ v ∧ v=ᵐ[volume.restrict U] f := by
  obtain ⟨a,hc,hs,h1⟩ := CompactSchwartzCutoffs.exists_cutoff isCompact_singleton hΩ
    (singleton_subset_iff.mpr hx)
  have h1x : ∀ᶠ y in 𝓝 x,a y=1 := by simpa using h1
  obtain ⟨U,hUsub,hU,hxU⟩ := mem_nhds_iff.mp h1x
  obtain ⟨v,hvs,hve⟩ := FourierRegularity.lp_all_sobolev_smooth_representative
    (localize hf a hc hs) (fun m ↦ localize_sobolev hΩ hf g hg hw m a hc hs)
  refine ⟨U ∩ Ω,hU.inter hΩ,⟨hxU,hx⟩,inter_subset_right,(v : Space n → F),hvs,?_⟩
  filter_upwards [ae_restrict_of_ae hve,ae_restrict_of_ae (localize_coe hf a hc hs),
    ae_restrict_mem (hU.inter hΩ).measurableSet] with y hy hl hyU
  rw [hy,hl,hUsub hyU.1,one_smul]

theorem theorem_I_8_37 {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {f : Space n → F} (hf : LocalLp.On f 2 volume Ω) (g : Fin n → Space n → F)
    (hg : ∀ j,ContDiffOn ℝ ∞ (g j) Ω) (hw : ∀ j,HasDbarOn Ω f (g j) j) :
    ∃ v : Space n → F,ContDiffOn ℝ ∞ v Ω ∧ v=ᵐ[volume.restrict Ω] f :=
  SmoothAEGluing.exists_smooth_of_local (fun _ hx ↦ smooth_representative_near hΩ hf g hg hw hx)

theorem smooth_of_continuous_weak_dbar {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {f : Space n → F} (hf : LocalLp.On f 2 volume Ω) (hfc : ContinuousOn f Ω)
    (g : Fin n → Space n → F) (hg : ∀ j,ContDiffOn ℝ ∞ (g j) Ω)
    (hw : ∀ j,HasDbarOn Ω f (g j) j) : ContDiffOn ℝ ∞ f Ω := by
  obtain ⟨v,hvs,hve⟩ := theorem_I_8_37 hΩ hf g hg hw
  exact hvs.congr (Measure.eqOn_open_of_ae_eq hve hΩ hvs.continuousOn hfc).symm

end ANNS.LocalWeakWirtinger
