module

import ANNS.ChapterI.GreeneOpenCells

/-! I.8.66. Triangulations give the compact cover. -/

noncomputable section
open ANNS ANNS.GreeneWu ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SimplicialStars
open scoped ContDiff Manifold

variable {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [T2Space M] [PreconnectedSpace M] [NoncompactSpace M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M] (Q : ScalarEquation M n m)

example (hn : 2 ≤ n) (hr : Q.kernel.Runge) (hl : Q.kernel.LocalDirections)
    {α : Type*} {P : PreAbstractSimplicialComplex α} (hp : Stars.Pure P n)
    (e : M ≃ₜ realization (Stars.subdivision P)) (hf : LocallyFinite (closedFaceIn (Stars.subdivision P))) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℝ) ∞ (fun x ↦ f x i) ∧
        ∀ a : M,∀ y ∈ (chartAt (Chart n) a).target,
          runSystem (Q.op a) (fun _ z ↦ (f ((chartAt (Chart n) a).symm z) i : ℂ)) 0 y = 0 :=
  Q.embedding_of_triangulation hn hr hl hp e hf
