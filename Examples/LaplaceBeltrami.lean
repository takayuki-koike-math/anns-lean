module

import ANNS.ChapterI.GreeneWeakRegularity
import ANNS.ChapterI.GreeneMetricContinuation

/-! I.8.66. Sign convention, weak regularity and the support theorem. -/

noncomputable section
open ANNS ANNS.GreeneWu ANNS.EllipticLocal ANNS.CoordinatePDE Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

open ANNS.GreeneWu.Beltrami
open Bundle RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}


example (hμ : IsRiemannianVolume n μ) (ho : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U) (hg : Test n U g) :
    (∫ p,lap n f p * g p ∂μ) = ∫ p,energy n f g p ∂μ :=
  green hμ ho hf hg

example (hμ : IsRiemannianVolume n μ) {L : Functional M}
    (hw : Beltrami.Weak n U L) (hb : Beltrami.Bounded n U L) (ho : IsOpen U) :
    ∃ f : M → ℝ,Harmonic n U f ∧ ∀ g,Test n U g → L g = ∫ p,f p * g p ∂μ :=
  hw.regularity hμ hb ho

omit [MeasurableSpace M] [BorelSpace M] in
example (h : Harmonic n Kᶜ f) (hk : IsClosed K)
    (hh : NoHoles K) (hc : HasCompactSupport f) : EqOn f 0 Kᶜ :=
  h.no_holes hk hh hc
