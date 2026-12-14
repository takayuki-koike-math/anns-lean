module

import ANNS.ChapterI.GreeneHarmonicEmbedding

/-! I.8.66. The real scalar theorem with only triangulation data. -/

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

open SimplicialStars Stars
open scoped Classical
variable [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M] [NoncompactSpace M]
    {α : Type*} {P : PreAbstractSimplicialComplex α}

example (hn : 2 ≤ n) (hp : Stars.Pure P n)
    (e : M ≃ₜ realization (subdivision P)) (hl : LocallyFinite (closedFaceIn (subdivision P))) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (fun x ↦ f x i) ∧
        lap n (fun x ↦ f x i) = 0 :=
  embedding hn hp e hl

example (hk : IsCompact K) (hh : NoHoles K) (hf : Near n K f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C(M,ℝ),Harmonic n univ g ∧ ∀ p ∈ K,|g p - f p| < ε := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let : IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p) :=
    metric_continuous n M
  exact runge hk hh hf ε hε
