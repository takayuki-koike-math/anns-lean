module

import ANNS.ChapterI.GreeneCriterion

/-! I.8.66. Scalar conditions sufficient for a proper smooth embedding. -/

noncomputable section
open ANNS ANNS.GreeneWu ANNS.EllipticLocal ANNS.CoordinatePDE
open scoped ContDiff Manifold

variable {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [T2Space M] [PreconnectedSpace M] [NoncompactSpace M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M] (P : ScalarEquation M n m)

example (hn : 2 ≤ n) (hr : P.kernel.Runge) (hl : P.kernel.LocalDirections)
    (C : Fin (n+1) → Colour M) (hc : ∀ x,∃ j i,x ∈ (C j).part i) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℝ) ∞ (fun x ↦ f x i) ∧
        ∀ a : M,∀ y ∈ (chartAt (Chart n) a).target,
          runSystem (P.op a) (fun _ z ↦ (f ((chartAt (Chart n) a).symm z) i : ℂ)) 0 y = 0 :=
  P.embedding hn hr hl C hc
