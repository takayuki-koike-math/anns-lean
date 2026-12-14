module

public import ANNS.ChapterI.GreeneScalar

/-! # I.8.66 — a proper smooth embedding by exactly 2n+1 real classical solutions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

open EllipticLocal CoordinatePDE

variable {n m : ℕ} {U K : Set (Chart n)} {A : Coefficients n 1 m}
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}
variable {φ : Chart n → M}

variable [ChartedSpace (Chart n) M]

namespace ScalarEquation
variable (P : ScalarEquation M n m)
variable [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
    [SecondCountableTopology M] [IsManifold 𝓘(ℝ,Chart n) ∞ M]

/-- Compact convergence and jet separation are conclusions of the construction.
For the Laplace–Beltrami operator the remaining inputs are the scalar and cover
lemmas in [GW]. The Euclidean finite-puncture theorem is unconditional. -/
theorem embedding (hn : 2 ≤ n) (hr : P.kernel.Runge) (hl : P.kernel.LocalDirections)
    (C : Fin (n+1) → Colour M) (hc : ∀ x,∃ j i,x ∈ (C j).part i) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℝ) ∞ (fun x ↦ f x i) ∧
        ∀ a : M,∀ y ∈ (chartAt (Chart n) a).target,
          runSystem (P.op a) (fun _ z ↦ (f ((chartAt (Chart n) a).symm z) i : ℂ)) 0 y = 0 := by
  obtain ⟨f,hf,hp,hi⟩ := P.kernel.proper_embedding hn hr hl C hc
  refine ⟨f,hp,hi,fun i ↦ ?_⟩
  obtain ⟨g,hg⟩ := hf i
  simp only [hg]
  exact ⟨P.kernel.regular g,fun a _ hy ↦ ((P.kernel.criterion g.val).mp g.property a).2 0 hy⟩

end ScalarEquation

end ANNS.GreeneWu
