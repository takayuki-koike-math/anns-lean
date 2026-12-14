module

public import ANNS.ChapterI.GreeneRungeGlobal

/-! # ANNS I.8.66 — proper harmonic embedding for a smooth Riemannian metric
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
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

variable (n M) in
theorem metric_continuous :
    IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p) := by
  have hs : IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p) := inferInstance
  obtain ⟨g,hg,he⟩ := hs.exists_contMDiff
  exact ⟨g,hg.continuous,he⟩

open SimplicialStars Stars
open scoped Classical
variable [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M] [NoncompactSpace M]
    {α : Type*} {P : PreAbstractSimplicialComplex α}

/-- Greene–Wu in real scalar notation. Only the topological triangulation is
supplied. No PDE or approximation hypotheses remain. -/
theorem embedding (hn : 2 ≤ n) (hp : Stars.Pure P n)
    (e : M ≃ₜ realization (subdivision P)) (hl : LocallyFinite (closedFaceIn (subdivision P))) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (fun x ↦ f x i) ∧
        lap n (fun x ↦ f x i) = 0 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let : IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p) :=
    metric_continuous n M
  let T : Triangulation M P.faces := ⟨subdivision P,e,hl⟩
  obtain ⟨C,hC⟩ := colours T (EllipticKernel.chart_rank hn) (subdivision_balanced hp)
  obtain ⟨f,hf,hproper,hemb⟩ := (equation n M).kernel.proper_embedding hn (runge_kernel n M)
    (local_directions n M) C hC
  refine ⟨f,hproper,hemb,fun i ↦ ?_⟩
  obtain ⟨g,hg⟩ := hf i
  have hs := harmonic_of_kernel g.property
  simp only [hg]
  exact ⟨contMDiffOn_univ.mp hs.1,funext fun _ ↦ hs.2 (mem_univ _)⟩


end Beltrami

end ANNS.GreeneWu
