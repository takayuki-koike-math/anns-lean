module

public import ANNS.ChapterI.GreeneColours
public import ANNS.ChapterI.GreeneLineComplex
public import ANNS.ChapterI.GreeneLineEmbedding

/-! # ANNS I.8.66 — Greene–Wu proper harmonic embedding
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

open Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M] [NoncompactSpace M]

/-- Real scalar formulation of ANNS I.8.66. The operator has the nonnegative sign. -/
theorem scalar_embedding (hn : 2 ≤ n) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (fun x ↦ f x i) ∧
        Beltrami.lap n (fun x ↦ f x i) = 0 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let : IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p) :=
    metric_continuous n M
  obtain ⟨C,hC⟩ := colours (M := M) hn
  obtain ⟨f,hf,hproper,hemb⟩ := (equation n M).kernel.proper_embedding hn (runge_kernel n M)
    (local_directions n M) C hC
  refine ⟨f,hproper,hemb,fun i ↦ ?_⟩
  obtain ⟨g,hg⟩ := hf i
  have hs := harmonic_of_kernel g.property
  simp only [hg]
  exact ⟨contMDiffOn_univ.mp hs.1,funext fun _ ↦ hs.2 (mem_univ _)⟩

/-- ANNS I.8.66 (Greene–Wu). In real dimension n ≥ 2 a connected noncompact
smooth Riemannian manifold properly embeds in ℝ^(2n+1) by real harmonic
functions. Harmonicity is membership in the Hodge kernel in degree zero
on the trivial flat unit complex line. No triangulation data are required. -/
theorem embedding (hn : 2 ≤ n) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,FlatLine.Harmonic n (fun x ↦ f x i) := by
  obtain ⟨f,hp,he,hf⟩ := scalar_embedding (M := M) hn
  exact ⟨f,hp,he,fun i ↦ FlatLine.harmonic_scalar.mpr (hf i)⟩

end ANNS.GreeneWu
