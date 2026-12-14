module

import ANNS.ChapterI.PlaneSeparation

/-! I.8.56 and I.8.58. Actual connected components without a tube or good cover. -/

open Set TopologicalSpace Bornology ANNS.Hypersurface
open scoped ContDiff Manifold

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

include E in
example {Y : Set M} (hy : IsClosed Y) (hc : IsConnected Y) (A : NormalFrame Y F)
    (h : Module.rank ℂ (ANNS.AlgebraicTopology.SingularCohomology M ℂ 1)=0) :
    Nat.card (ConnectedComponents ↥(Yᶜ))=2 :=
  (A.separation E hy hc).2 h

example {Y : Set (Fin 2 → ℝ)} (hy : IsCompact Y) (hc : IsConnected Y) (A : LocalHyperplane Y ℝ) :
    ∃ x ∈ Yᶜ,∃ y ∈ Yᶜ, Disjoint (connectedComponentIn Yᶜ x) (connectedComponentIn Yᶜ y) ∧
      Yᶜ=connectedComponentIn Yᶜ x ∪ connectedComponentIn Yᶜ y ∧
      IsBounded (connectedComponentIn Yᶜ x) ∧ ¬ IsBounded (connectedComponentIn Yᶜ y) :=
  (plane_separation hy hc A).2
