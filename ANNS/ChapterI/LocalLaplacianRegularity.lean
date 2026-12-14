module

public import ANNS.ChapterI.LocalWeakLaplacian
public import ANNS.ChapterI.LocalSobolevSmooth
public import ANNS.ChapterI.ContinuousLocalLp

/-! # Local smooth representatives for weak Poisson equations

On any open subset of a finite-dimensional real inner product space,
an actual locally L2 function with smooth weak Laplacian has a smooth
representative. The proof starts with L2, gains one Sobolev order at each
cutoff step, and applies the proved all-orders Fourier representation.
Arbitrary complete complex Hilbert fibers are allowed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution LineDeriv
open scoped SchwartzMap Laplacian ContDiff

namespace ANNS.LocalWeakLaplacian
open LocalFourierCutoff DistributionCutoffs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem sobolev_sum {ι : Type*} (a : Finset ι) {s : ℝ}
    (u : ι → 𝓢'(E,F)) (h : ∀ i ∈ a,MemSobolev s 2 (u i)) :
    MemSobolev s 2 (∑ i ∈ a,u i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i a)).add
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem localized_smooth {Ω : Set E} (hΩ : IsOpen Ω) {g : E → F}
    (hg : LocalLp.On g 2 volume Ω) (hgs : ContDiffOn ℝ ∞ g Ω)
    (a : 𝓢(E,ℂ)) (hc : HasCompactSupport (a : E → ℂ))
    (hs : tsupport (a : E → ℂ) ⊆ Ω) :
    (localize hg a hc hs : 𝓢'(E,F))=
      SchwartzMap.toTemperedDistributionCLM E F volume (smoothProduct hΩ hgs a hc hs) := by
  ext φ
  simp only [Lp.toTemperedDistribution_apply,SchwartzMap.toTemperedDistributionCLM_apply_apply]
  apply integral_congr_ae
  filter_upwards [localize_coe hg a hc hs] with x hx
  rw [hx,smoothProduct_apply]

theorem localize_sobolev {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → F}
    (hf : LocalLp.On f 2 volume Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hw : HasLaplacianOn Ω f g) (m : ℕ) :
    ∀ (a : 𝓢(E,ℂ)) (hc : HasCompactSupport (a : E → ℂ))
      (hs : tsupport (a : E → ℂ) ⊆ Ω),
      MemSobolev (m : ℝ) 2 (localize hf a hc hs : 𝓢'(E,F)) := by
  have hgL : LocalLp.On g 2 volume Ω := LocalLp.continuousOn volume 2 hΩ hg.continuousOn
  induction m with
  | zero =>
    intro a hc hs
    simpa only [Nat.cast_zero] using memSobolev_zero_iff.mpr ⟨localize hf a hc hs,rfl⟩
  | succ m ih =>
    intro a hc hs
    have hΔ : MemSobolev ((m : ℝ)-1) 2 (Δ (localize hf a hc hs : 𝓢'(E,F))) := by
      rw [localize_laplacian (stdOrthonormalBasis ℝ E) hf hgL hw a hc hs]
      apply MemSobolev.sub
      · apply MemSobolev.add
        · rw [localized_smooth hΩ hgL hg a hc hs]
          exact SchwartzMap.memSobolev _
        · apply MemSobolev.smul
          apply sobolev_sum
          intro i _
          exact (ih _ _ _).lineDerivOp
      · exact (ih _ _ _).mono (by linarith)
    have hh := EuclideanRegularity.laplacian_reverse ((ih a hc hs).mono (show (m : ℝ)-1 ≤ m by linarith)) hΔ
    convert hh using 1
    push_cast
    ring

theorem smooth_representative {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → F}
    (hf : LocalLp.On f 2 volume Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hw : HasLaplacianOn Ω f g) :
    ∃ v : E → F,ContDiffOn ℝ ∞ v Ω ∧ v=ᵐ[volume.restrict Ω] f :=
  smooth_of_all_localizations hΩ hf (fun a hc hs m ↦ localize_sobolev hΩ hf hg hw m a hc hs)

theorem smooth_of_continuous {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → F}
    (hf : ContinuousOn f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hw : HasLaplacianOn Ω f g) : ContDiffOn ℝ ∞ f Ω := by
  obtain ⟨v,hv,he⟩ := smooth_representative hΩ (LocalLp.continuousOn volume 2 hΩ hf) hg hw
  exact hv.congr (Measure.eqOn_open_of_ae_eq he hΩ hv.continuousOn hf).symm

end ANNS.LocalWeakLaplacian
