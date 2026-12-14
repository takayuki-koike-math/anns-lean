module

public import ANNS.ChapterI.LocalDbarBootstrap
public import ANNS.ChapterI.LocalWeakTestProducts

/-! # Localized L2 algebra and the weak cutoff equation

All identities compare actual L2 classes through their a.e. representatives.
Locally smooth coefficients are absorbed into compact Schwartz cutoffs; no
global extension or growth hypothesis on those coefficients is introduced.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution
open scoped SchwartzMap ContDiff

namespace ANNS.LocalFourierCutoff
open WeakWirtinger LocalWeakWirtinger

section algebra
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem localize_sub {Ω : Set E} {f g : E → F}
    (hf : LocalLp.On f 2 volume Ω) (hg : LocalLp.On g 2 volume Ω)
    (hfg : LocalLp.On (f-g) 2 volume Ω) (a : 𝓢(E,ℂ))
    (hc : HasCompactSupport (a : E → ℂ)) (hs : tsupport (a : E → ℂ) ⊆ Ω) :
    localize hfg a hc hs=localize hf a hc hs-localize hg a hc hs := by
  apply Lp.ext
  filter_upwards [localize_coe hfg a hc hs,localize_coe hf a hc hs,localize_coe hg a hc hs,
    Lp.coeFn_sub (localize hf a hc hs) (localize hg a hc hs)] with x hfgx hfx hgx hsub
  simp only [hfgx,hsub,Pi.sub_apply,hfx,hgx,smul_sub]

theorem localize_sum {ι : Type*} [Fintype ι] {Ω : Set E} (f : ι → E → F)
    (hf : ∀ i,LocalLp.On (f i) 2 volume Ω) (hsum : LocalLp.On (∑ i,f i) 2 volume Ω)
    (a : 𝓢(E,ℂ)) (hc : HasCompactSupport (a : E → ℂ))
    (hs : tsupport (a : E → ℂ) ⊆ Ω) :
    localize hsum a hc hs=∑ i,localize (hf i) a hc hs := by
  classical
  apply Lp.ext
  filter_upwards [localize_coe hsum a hc hs,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ localize (hf i) a hc hs),
    ae_all_iff.mpr (fun i ↦ localize_coe (hf i) a hc hs)] with x hx hsx hfx
  rw [hx,hsx]
  simp only [Finset.sum_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ (hfx i).symm)

end algebra

theorem localize_smooth_mul {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {f c : Space n → ℂ} (hf : LocalLp.On f 2 volume Ω) (hcs : ContDiffOn ℝ ∞ c Ω)
    (hcf : LocalLp.On (fun x ↦ c x*f x) 2 volume Ω)
    (a : 𝓢(Space n,ℂ)) (hc : HasCompactSupport (a : Space n → ℂ))
    (hs : tsupport (a : Space n → ℂ) ⊆ Ω) :
    localize hcf a hc hs=localize hf (productTest hΩ hcs a hc hs)
      (productTest_compact hΩ hcs a hc hs) ((productTest_tsupport hΩ hcs a hc hs).trans hs) := by
  apply Lp.ext
  filter_upwards [localize_coe hcf a hc hs,
    localize_coe hf (productTest hΩ hcs a hc hs) _ _] with x hx hy
  rw [hx,hy,productTest_apply]
  simp only [smul_eq_mul]
  ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem localize_dbar_of_localLp {n : ℕ} {Ω : Set (Space n)}
    {f g : Space n → F} (hf : LocalLp.On f 2 volume Ω) (hg : LocalLp.On g 2 volume Ω)
    (j : Fin n) (hw : HasDbarOn Ω f g j) (a : 𝓢(Space n,ℂ))
    (hc : HasCompactSupport (a : Space n → ℂ)) (hs : tsupport (a : Space n → ℂ) ⊆ Ω) :
    WirtingerSobolev.dbar j (localize hf a hc hs : 𝓢'(Space n,F))=
      (localize hf (WirtingerEnergy.dbar j a)
        (hc.of_isClosed_subset (isClosed_tsupport _) (dbar_tsupport j a))
        ((dbar_tsupport j a).trans hs) : 𝓢'(Space n,F))+
      (localize hg a hc hs : 𝓢'(Space n,F)) := by
  let K := tsupport (a : Space n → ℂ)
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hfK : MemLp f 2 (volume.restrict K) := hf.memLp_compact hs hc
  have hgK : MemLp g 2 (volume.restrict K) := hg.memLp_compact hs hc
  have he := CutoffWirtinger.localized_dbar a (LocalL2Extension.zeroLp hK hfK) j
    (DistributionCutoffs.lp volume a (LocalL2Extension.zeroLp hK hgK))
    (weighted_equation hK hfK hgK j (hw.mono hs) a hc Subset.rfl)
  rw [map_add] at he
  rw [localize_eq_lp_zero hf a hc hs hK hfK Subset.rfl,
    localize_eq_lp_zero hf (WirtingerEnergy.dbar j a) _ _ hK hfK (dbar_tsupport j a),
    localize_eq_lp_zero hg a hc hs hK hgK Subset.rfl]
  exact he

end ANNS.LocalFourierCutoff
