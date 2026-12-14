module

import ANNS.ChapterI.GreeneLineComplex
import ANNS.ChapterI.GreeneLineEmbedding

/-! I.8.66. Agreement on arbitrary smooth functions and the original flat-line formulation. -/

noncomputable section
open ANNS ANNS.GreeneWu ANNS.EllipticLocal ANNS.CoordinatePDE Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

open Bundle FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
open ManifoldZeroCohomology
variable {F G : M → ℂ}
variable [T2Space M] [SecondCountableTopology M]

section
variable [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Chart n) (fun x : M ↦ TangentSpace 𝓘(ℝ,Chart n) x)]

example (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) :
    realForm A hf ∈ LinearMap.ker (Hodge.laplacian (geometry A) (connection A) 0).map ↔
      Beltrami.lap n f = 0 := harmonic_iff A hf

example (hF : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) ∞ F) (x : M) :
    value A ((laplace A).map (ofFunction A hF)) x =
      (Beltrami.lap n (fun z ↦ (F z).re) x : ℂ) +
        Complex.I * (Beltrami.lap n (fun z ↦ (F z).im) x : ℂ) := laplace_complex A hF x
end

open SimplicialStars Stars
open scoped Classical
variable [PreconnectedSpace M] [NoncompactSpace M]
    {α : Type*} {P : PreAbstractSimplicialComplex α}

example (hn : 2 ≤ n) (hp : Stars.Pure P n)
    (e : M ≃ₜ realization (subdivision P)) (hl : LocallyFinite (closedFaceIn (subdivision P))) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,Harmonic n (fun x ↦ f x i) :=
  embedding_of_triangulation hn hp e hl
