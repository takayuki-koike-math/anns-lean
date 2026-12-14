module

import ANNS.ChapterI.GreeneRungeThickening

/-! I.8.66. Approximation on a larger open set, with no global extension premise. -/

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

variable [PreconnectedSpace M] [NoncompactSpace M]
variable {D V : Set M}

example (hμ : IsRiemannianVolume n μ) (hk : IsCompact K) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ f,Test n K f → ‖ltwo μ f‖ ≤ C * ‖ltwo μ (lap n f)‖ :=
  lap_estimate hμ hk

example [FirstCountableTopology M] (hμ : IsRiemannianVolume n μ)
    (ho : IsOpen U) (hf : Harmonic n U f)
    (hd : IsCompact D) (hh : NoHoles D) (hu : D ⊆ U)
    (hk : IsCompact K) (hs : K ⊆ interior D)
    (hv : IsOpen V) (hc : IsCompact (closure V)) (hv' : K ⊆ V)
    (ε : ℝ) (hε : 0 < ε) : ∃ v,Harmonic n V v ∧ ∀ p ∈ K,|v p - f p| < ε :=
  runge_window hμ ho hf hd hh hu hk hs hv hc hv' ε hε
