module

import ANNS.ChapterI.EmbeddedBoundaryFormula

/-! Remark I.8.22 for a properly embedded submanifold in arbitrary codimension. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Topology Bundle MeasureTheory TopologicalSpace ANNS EmbeddedBoundary ManifoldExteriorDerivative
open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {Y : Set M}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))


variable [T2Space M] [SigmaCompactSpace M] (K : CompactExhaustion M) {ι : Type*}
    (c : ι → Slice E Y n) (hp : IsProperMap (Subtype.val : Y → M))
    (hc : ∀ x ∈ Y,∃ i,x ∈ (c i).chart.source)
    (ho : ∀ i j,(c i).patch.Agrees (c j).patch)

example (q : ℕ) :
    currentD A K q ((ofSlices hp c hc ho).current A K)=
      ((-1 : ℂ)^(q+1)) • (ofSlices hp c hc ho).boundaryCurrent A K :=
  stokes_of_slices A K hp c hc ho q

example {κ : Type*} (B : EmbeddedBoundary.Atlas E Y n κ) :
    B.boundary=(ofSlices hp c hc ho).boundary ∧ IsClosed B.boundary :=
  ⟨B.boundary_eq _,B.boundary_closed⟩

example (B : EmbeddedBoundary.Atlas E Y n ι) (f : (A.formCover (Fin n)).TestSpace K)
    (i : ι) (L : Compacts M) (hL : (L : Set M) ⊆ B.patches i)
    (hf : f.val ∈ (A.formCover (Fin n)).supported L) :
    B.current A K (testDCLM A K f)=(B.patch i).trace A f.val :=
  (B.stokes A K f).trans (B.single_face A K i f L hL hf)
