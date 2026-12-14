module

import ANNS.ChapterI.GreeneTheorem

/-! I.8.66. The proper embedding and the degree-zero kernel, with no triangulation hypothesis. -/

noncomputable section
open ANNS ANNS.GreeneWu ANNS.EllipticLocal ANNS.CoordinatePDE Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

open Bundle
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M] [NoncompactSpace M]

example (hn : 2 ≤ n) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,FlatLine.Harmonic n (fun x ↦ f x i) :=
  GreeneWu.embedding hn

example (hn : 2 ≤ n) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (fun x ↦ f x i) ∧
        Beltrami.lap n (fun x ↦ f x i) = 0 :=
  GreeneWu.scalar_embedding hn

example (hn : 2 ≤ n) :
    ∃ C : Fin (n+1) → Colour M,∀ x,∃ j i,x ∈ (C j).part i :=
  GreeneWu.colours hn

variable [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Chart n) (fun x : M ↦ TangentSpace 𝓘(ℝ,Chart n) x)]

example (hn : 2 ≤ n) (A : FlatLine.Centers n M) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,∃ hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (fun x ↦ f x i),
        FlatLine.realForm A hf ∈ LinearMap.ker
          (Hodge.laplacian (FlatLine.geometry A) (FlatLine.connection A) 0).map := by
  obtain ⟨f,hp,he,hf⟩ := GreeneWu.embedding (M := M) hn
  refine ⟨f,hp,he,fun i ↦ ?_⟩
  obtain ⟨h,_,hall⟩ := hf i
  exact ⟨h,hall A⟩
