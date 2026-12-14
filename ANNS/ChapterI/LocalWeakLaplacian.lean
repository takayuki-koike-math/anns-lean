module

public import ANNS.ChapterI.LaplacianCutoffIdentity
public import ANNS.ChapterI.LocalSmoothCutoff

/-! # Actual local weak Laplacians and their compact localization

The weak equation uses ordinary integrals against compact smooth tests on
the open domain. Its cutoff identity is derived, including both commutator
terms; it is not an assumed elliptic estimate or regularity input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution LineDeriv
open scoped SchwartzMap Laplacian

namespace ANNS.LocalWeakLaplacian
open LocalFourierCutoff DistributionCutoffs

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [Fintype ι]

def HasLaplacianOn (Ω : Set E) (f g : E → F) : Prop :=
  ∀ φ : 𝓢(E,ℂ),HasCompactSupport (φ : E → ℂ) → tsupport (φ : E → ℂ) ⊆ Ω →
    ∫ x,φ x • g x=∫ x,(Δ φ : 𝓢(E,ℂ)) x • f x

omit [CompleteSpace F] in
theorem HasLaplacianOn.mono {U V : Set E} {f g : E → F}
    (h : HasLaplacianOn V f g) (hUV : U ⊆ V) : HasLaplacianOn U f g :=
  fun φ hc hs ↦ h φ hc (hs.trans hUV)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem product_tsupport (a φ : 𝓢(E,ℂ)) :
    tsupport (SchwartzMap.smulLeftCLM ℂ a φ : E → ℂ) ⊆ tsupport (a : E → ℂ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply subset_closure
  intro ha
  exact hx (by simp [SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth,ha])

theorem lp_distribution_coe (a : 𝓢(E,ℂ)) (u : Lp F 2 (volume : Measure E)) :
    (lp volume a u : 𝓢'(E,F))=smulLeftCLM F a (u : 𝓢'(E,F)) :=
  lp_distribution volume a u

theorem weighted_equation {Ω : Set E} (hΩ : MeasurableSet Ω) {f g : E → F}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (hw : HasLaplacianOn Ω f g) (a : 𝓢(E,ℂ)) (hc : HasCompactSupport (a : E → ℂ))
    (hs : tsupport (a : E → ℂ) ⊆ Ω) :
    smulLeftCLM F a (Δ (LocalL2Extension.zeroLp hΩ hf : 𝓢'(E,F)))=
      (lp volume a (LocalL2Extension.zeroLp hΩ hg) : 𝓢'(E,F)) := by
  rw [lp_distribution_coe]
  ext φ
  simp only [smulLeftCLM_apply_apply,laplacian_apply_apply,Lp.toTemperedDistribution_apply]
  have hψ := (product_tsupport a φ).trans hs
  have hψc : HasCompactSupport (SchwartzMap.smulLeftCLM ℂ a φ : E → ℂ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (product_tsupport a φ)
  rw [LocalL2Extension.integral_test hΩ hf _ ((laplacian_tsupport _).trans hψ),
    LocalL2Extension.integral_test hΩ hg _ hψ]
  exact (hw _ hψc hψ).symm

theorem localize_laplacian (b : OrthonormalBasis ι ℝ E) {Ω : Set E} {f g : E → F}
    (hf : LocalLp.On f 2 volume Ω) (hg : LocalLp.On g 2 volume Ω)
    (hw : HasLaplacianOn Ω f g) (a : 𝓢(E,ℂ)) (hc : HasCompactSupport (a : E → ℂ))
    (hs : tsupport (a : E → ℂ) ⊆ Ω) :
    Δ (localize hf a hc hs : 𝓢'(E,F))=(localize hg a hc hs : 𝓢'(E,F))+
      (2 : ℂ) • (∑ i,lineDerivOp (b i) (localize hf (lineDerivOp (b i) a)
        (hc.of_isClosed_subset (isClosed_tsupport _) (lineDeriv_tsupport _ _))
        ((lineDeriv_tsupport _ _).trans hs) : 𝓢'(E,F)))-
      (localize hf (Δ a) (hc.of_isClosed_subset (isClosed_tsupport _) (laplacian_tsupport _))
        ((laplacian_tsupport _).trans hs) : 𝓢'(E,F)) := by
  let K := tsupport (a : E → ℂ)
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hfK : MemLp f 2 (volume.restrict K) := hf.memLp_compact hs hc
  have hgK : MemLp g 2 (volume.restrict K) := hg.memLp_compact hs hc
  rw [localize_eq_lp_zero hf a hc hs hK hfK Subset.rfl,lp_distribution_coe,
    distribution_laplacian_product b,
    weighted_equation hK hfK hgK (hw.mono hs) a hc Subset.rfl,
    ← localize_eq_lp_zero hg a hc hs hK hgK Subset.rfl]
  congr 1
  · congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [localize_eq_lp_zero hf (lineDerivOp (b i) a) _ _ hK hfK (lineDeriv_tsupport _ _),
      lp_distribution_coe]
  · rw [localize_eq_lp_zero hf (Δ a) _ _ hK hfK (laplacian_tsupport _),lp_distribution_coe]

end ANNS.LocalWeakLaplacian
