module

public import ANNS.ChapterI.TorusConvolutionPairing

/-! # I.8.38: smooth periodic convolution equals the actual L2 mollifier

Continuous test functions are dense in torus L2. Fubini therefore identifies
the pointwise convolution class with the existing Bochner average, rather
than imposing that identification as a hypothesis.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ENNReal ContDiff ComplexConjugate

namespace ANNS.TorusL2

theorem test_toLp {n : ℕ} (φ ψ : C(Torus n,ℂ)) :
    test φ (ContinuousMap.toLp 2 (haar n) ℂ ψ)=∫ t,conj (φ t)*ψ t ∂haar n := by
  change inner ℂ (ContinuousMap.toLp 2 (haar n) ℂ φ) (ContinuousMap.toLp 2 (haar n) ℂ ψ)=_
  rw [ContinuousMap.inner_toLp]
  simp only [mul_comm]

theorem test_separates {n : ℕ} {u v : Space n} (h : ∀ φ : C(Torus n,ℂ),test φ u=test φ v) : u=v := by
  apply ext_inner_left ℂ
  intro w
  exact (ContinuousMap.toLp_denseRange ℂ (haar n) ℂ (p := 2) (by norm_num)).induction_on
    w (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) h

def convolutionL2 {n : ℕ} {θ : (Fin n → ℝ) → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : Space n) : Space n :=
  ContinuousMap.toLp 2 (haar n) ℂ (convolutionCM hc hs u)

theorem convolutionL2_ae {n : ℕ} {θ : (Fin n → ℝ) → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : Space n) :
    (convolutionL2 hc hs u : Torus n → ℂ)=ᵐ[haar n] convolution θ u :=
  (convolutionCM hc hs u).coeFn_toLp (p := 2) (𝕜 := ℂ) (haar n)

theorem mollify_eq_convolutionL2 {n : ℕ} {θ : (Fin n → ℝ) → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : Space n) :
    mollify n θ u=convolutionL2 hc hs u := by
  apply test_separates
  intro φ
  rw [mollify_test hc.continuous hs]
  change _=test φ (ContinuousMap.toLp 2 (haar n) ℂ (convolutionCM hc hs u))
  rw [test_toLp]
  exact (convolution_test (hc.continuous.integrable_of_hasCompactSupport hs) u φ).symm

theorem compactLift_convolution_ae {n : ℕ} {θ : (Fin n → ℝ) → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : Space n)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    (compactLift hK (convolutionL2 hc hs u) : (Fin n → ℝ) → ℂ)=ᵐ[volume.restrict K]
      PointwiseMollifiers.point volume θ (lift (u : Torus n → ℂ)) := by
  have hq : QuasiMeasurePreserving (quotientMap n) (volume.restrict K) (haar n) :=
    ⟨(quotientMap_continuous n).aemeasurable,Measure.absolutelyContinuous_of_le_smul (compact_bound hK)⟩
  have h := (convolutionL2_ae hc hs u).comp_tendsto hq.tendsto_ae
  change lift (convolutionL2 hc hs u : Torus n → ℂ)=ᵐ[volume.restrict K]
    lift (convolution θ (u : Torus n → ℂ)) at h
  rw [convolution_lift] at h
  exact (compactLift_coe hK _).trans h

end ANNS.TorusL2
