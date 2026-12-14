module

import ANNS.ChapterI.GreeneCoordinatesAtlas
import ANNS.ChapterI.GreeneLineRunge

/-! I.8.66. Using intrinsic local coordinates and global harmonic approximation. -/

noncomputable section
open ANNS ANNS.GreeneWu ANNS.EllipticLocal ANNS.CoordinatePDE Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

open Bundle
open Bundle RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M] [NoncompactSpace M]


example {K : Set M} {f : M → ℝ} (hk : IsCompact K) (hh : NoHoles K)
    (hf : Beltrami.Near n K f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : M → ℝ,FlatLine.Harmonic n g ∧ ∀ p ∈ K,|g p - f p| < ε :=
  FlatLine.runge hk hh hf ε hε

example (a : M) :
    ∃ e : OpenPartialHomeomorph M (Chart n),a ∈ e.source ∧
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ,Chart n) ∞ M ∧
      ∀ i : Fin n,Beltrami.Harmonic n e.source (fun p ↦ e p i) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let : IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p) :=
    Beltrami.metric_continuous n M
  exact Beltrami.harmonic_coordinates a
