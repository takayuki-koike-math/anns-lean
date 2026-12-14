module

public import ANNS.ChapterI.GreeneRungeGlobal
public import ANNS.ChapterI.GreeneLineEmbedding

/-! # Harmonic Runge approximation in the Hodge kernel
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

/-- Uniform Runge approximation with global solutions in the degree-zero Hodge kernel. -/
theorem FlatLine.runge {K : Set M} {f : M → ℝ} (hk : IsCompact K) (hh : NoHoles K)
    (hf : Beltrami.Near n K f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : M → ℝ,FlatLine.Harmonic n g ∧ ∀ p ∈ K,|g p - f p| < ε := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let : IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p) :=
    metric_continuous n M
  obtain ⟨g,hg,h⟩ := Beltrami.runge hk hh hf ε hε
  exact ⟨g,FlatLine.harmonic_scalar.mpr
    ⟨contMDiffOn_univ.mp hg.1,funext fun _ ↦ hg.2 (mem_univ _)⟩,h⟩

end ANNS.GreeneWu
