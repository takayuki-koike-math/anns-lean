module

public import ANNS.ChapterI.LocalSmoothCutoff
public import ANNS.ChapterI.ContinuousLocalLp

/-! # Arbitrarily high local Sobolev regularity for smooth weak d-bar data

For every compactly supported smooth cutoff a in the domain, the same actual
L2 class a*f belongs to all integer Sobolev orders. The induction uses the
proved product equation dbar(a*f)=(dbar a)*f+a*g, whose first term is covered
by the preceding induction hypothesis and whose second term is Schwartz.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set Function MeasureTheory TemperedDistribution
open scoped SchwartzMap ContDiff

namespace ANNS.LocalFourierCutoff
open WeakWirtinger LocalWeakWirtinger

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem localize_smooth_distribution {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {g : Space n → F} (hg : LocalLp.On g 2 volume Ω) (hgs : ContDiffOn ℝ ∞ g Ω)
    (a : 𝓢(Space n,ℂ)) (hc : HasCompactSupport (a : Space n → ℂ))
    (hs : tsupport (a : Space n → ℂ) ⊆ Ω) :
    (localize hg a hc hs : 𝓢'(Space n,F))=
      SchwartzMap.toTemperedDistributionCLM (Space n) F volume (smoothProduct hΩ hgs a hc hs) := by
  ext φ
  simp only [Lp.toTemperedDistribution_apply,SchwartzMap.toTemperedDistributionCLM_apply_apply]
  apply integral_congr_ae
  filter_upwards [localize_coe hg a hc hs] with x hx
  rw [hx,smoothProduct_apply]

theorem localize_dbar {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {f g : Space n → F} (hf : LocalLp.On f 2 volume Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (j : Fin n) (hw : HasDbarOn Ω f g j) (a : 𝓢(Space n,ℂ))
    (hc : HasCompactSupport (a : Space n → ℂ)) (hs : tsupport (a : Space n → ℂ) ⊆ Ω) :
    WirtingerSobolev.dbar j (localize hf a hc hs : 𝓢'(Space n,F))=
      (localize hf (WirtingerEnergy.dbar j a)
        (hc.of_isClosed_subset (isClosed_tsupport _) (dbar_tsupport j a))
        ((dbar_tsupport j a).trans hs) : 𝓢'(Space n,F))+
      SchwartzMap.toTemperedDistributionCLM (Space n) F volume (smoothProduct hΩ hg a hc hs) := by
  have hgL : LocalLp.On g 2 volume Ω := LocalLp.continuousOn volume 2 hΩ hg.continuousOn
  let K := tsupport (a : Space n → ℂ)
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hfK : MemLp f 2 (volume.restrict K) := hf.memLp_compact hs hc
  have hgK : MemLp g 2 (volume.restrict K) := hgL.memLp_compact hs hc
  have he := CutoffWirtinger.localized_dbar a (LocalL2Extension.zeroLp hK hfK) j
    (DistributionCutoffs.lp volume a (LocalL2Extension.zeroLp hK hgK))
    (weighted_equation hK hfK hgK j (hw.mono hs) a hc Subset.rfl)
  rw [map_add] at he
  rw [localize_eq_lp_zero hf a hc hs hK hfK Subset.rfl,
    localize_eq_lp_zero hf (WirtingerEnergy.dbar j a) _ _ hK hfK (dbar_tsupport j a),
    ← localize_smooth_distribution hΩ hgL hg a hc hs,
    localize_eq_lp_zero hgL a hc hs hK hgK Subset.rfl]
  exact he

theorem localize_sobolev {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {f : Space n → F} (hf : LocalLp.On f 2 volume Ω) (g : Fin n → Space n → F)
    (hg : ∀ j,ContDiffOn ℝ ∞ (g j) Ω) (hw : ∀ j,HasDbarOn Ω f (g j) j) (m : ℕ) :
    ∀ (a : 𝓢(Space n,ℂ)) (hc : HasCompactSupport (a : Space n → ℂ))
      (hs : tsupport (a : Space n → ℂ) ⊆ Ω),
      MemSobolev (m : ℝ) 2 (localize hf a hc hs : 𝓢'(Space n,F)) := by
  induction m with
  | zero =>
    intro a hc hs
    simpa only [Nat.cast_zero] using memSobolev_zero_iff.mpr ⟨localize hf a hc hs,rfl⟩
  | succ m ih =>
    intro a hc hs
    have hd : ∀ j : Fin n,MemSobolev (m : ℝ) 2
        (WirtingerSobolev.dbar j (localize hf a hc hs : 𝓢'(Space n,F))) := by
      intro j
      rw [localize_dbar hΩ hf (hg j) j (hw j) a hc hs]
      exact (ih _ _ _).add (SchwartzMap.memSobolev _)
    simpa only [Nat.cast_add,Nat.cast_one] using WirtingerSobolev.dbar_reverse (ih a hc hs) hd

end ANNS.LocalFourierCutoff
