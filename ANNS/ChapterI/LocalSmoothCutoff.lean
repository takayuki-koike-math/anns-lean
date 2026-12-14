module

public import ANNS.ChapterI.LocalDbarCutoff
public import ANNS.ChapterI.LocalLp
public import ANNS.ChapterI.CompactSchwartzCutoffs

/-! # Actual compact localization of locally L2 functions and smooth data

The localization is the L2 class of the actual product a*f. Smoothness of f
is needed only on the open set containing the compact support of a. These
constructions keep the same function throughout the I.8.37 bootstrap.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped SchwartzMap ContDiff

namespace ANNS.LocalFourierCutoff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem supported_smul_smooth {Ω : Set E} (hΩ : IsOpen Ω)
    {g : E → F} (hg : ContDiffOn ℝ ∞ g Ω) (a : 𝓢(E,ℂ))
    (hs : tsupport (a : E → ℂ) ⊆ Ω) : ContDiff ℝ ∞ (fun x ↦ a x • g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact (a.contDiffAt ⊤).smul (hg.contDiffAt (hΩ.mem_nhds hx))
  · have hz : (a : E → ℂ)=ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hs h))
    have hzero : ContDiffAt ℝ ∞ (fun _ : E ↦ (0 : F)) x := contDiffAt_const
    apply hzero.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy,zero_smul]

def smoothProduct {Ω : Set E} (hΩ : IsOpen Ω) {g : E → F}
    (hg : ContDiffOn ℝ ∞ g Ω) (a : 𝓢(E,ℂ))
    (hc : HasCompactSupport (a : E → ℂ)) (hs : tsupport (a : E → ℂ) ⊆ Ω) : 𝓢(E,F) :=
  (hc.smul_right (f' := g)).toSchwartzMap (supported_smul_smooth hΩ hg a hs)

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem smoothProduct_apply {Ω : Set E} (hΩ : IsOpen Ω) {g : E → F}
    (hg : ContDiffOn ℝ ∞ g Ω) (a : 𝓢(E,ℂ))
    (hc : HasCompactSupport (a : E → ℂ)) (hs : tsupport (a : E → ℂ) ⊆ Ω) (x : E) :
    smoothProduct hΩ hg a hc hs x=a x • g x := rfl

def localize {Ω : Set E} {f : E → F} (hf : LocalLp.On f 2 volume Ω)
    (a : 𝓢(E,ℂ)) (hc : HasCompactSupport (a : E → ℂ))
    (hs : tsupport (a : E → ℂ) ⊆ Ω) : Lp F 2 (volume : Measure E) :=
  DistributionCutoffs.lp volume a (LocalL2Extension.zeroLp (isClosed_tsupport _).measurableSet
    (hf.memLp_compact hs hc))

omit [CompleteSpace F] in
theorem lp_zero_coe {U : Set E} (hU : MeasurableSet U) {f : E → F}
    (hf : MemLp f 2 (volume.restrict U)) (a : 𝓢(E,ℂ))
    (hs : tsupport (a : E → ℂ) ⊆ U) :
    (DistributionCutoffs.lp volume a (LocalL2Extension.zeroLp hU hf) : E → F)=ᵐ[volume]
      (fun x ↦ a x • f x) := by
  filter_upwards [DistributionCutoffs.lp_coe volume a (LocalL2Extension.zeroLp hU hf),
    LocalL2Extension.zeroLp_coe hU hf] with x hx hz
  rw [hx,hz]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU]
  · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hxU (hs h))]
    simp only [zero_smul]

omit [CompleteSpace F] in
theorem localize_coe {Ω : Set E} {f : E → F} (hf : LocalLp.On f 2 volume Ω)
    (a : 𝓢(E,ℂ)) (hc : HasCompactSupport (a : E → ℂ))
    (hs : tsupport (a : E → ℂ) ⊆ Ω) :
    (localize hf a hc hs : E → F)=ᵐ[volume] (fun x ↦ a x • f x) :=
  lp_zero_coe _ _ a Subset.rfl

omit [CompleteSpace F] in
theorem localize_eq_lp_zero {Ω U : Set E} {f : E → F} (hf : LocalLp.On f 2 volume Ω)
    (a : 𝓢(E,ℂ)) (hc : HasCompactSupport (a : E → ℂ))
    (hs : tsupport (a : E → ℂ) ⊆ Ω) (hU : MeasurableSet U)
    (hfU : MemLp f 2 (volume.restrict U)) (hsU : tsupport (a : E → ℂ) ⊆ U) :
    localize hf a hc hs=DistributionCutoffs.lp volume a (LocalL2Extension.zeroLp hU hfU) := by
  apply Lp.ext
  exact (localize_coe hf a hc hs).trans (lp_zero_coe hU hfU a hsU).symm

end ANNS.LocalFourierCutoff
