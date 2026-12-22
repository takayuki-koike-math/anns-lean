import ANNS.ChapterIII.CurvePositivity

/-! Compact curves. Positivity, arbitrary embedding dimension, and the universal covering map. -/

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry.CurveIndex HolBundle
open scoped LinearAlgebra.Projectivization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [SecondCountableTopology X] {A : Atlas X} (b : A.Pure 1)

example (M : HolBundle.Object A 1) (h : 0 < algebraicDegree b (Line.cl M)) :
    ∃ g : M.data.Metric,g.IsPositive :=
  ((theorem_2_177 b).2 M).mpr h

example (M : HolBundle.Object A 1)
    (h : 2 * (genus A : ℤ) < algebraicDegree b (Line.cl M)) :
    KodairaEmbedding.VeryAmple M :=
  very_ample_high b M h

include b in
example {n : ℕ} (h : genus A < n) :
    ∃ F : X → ℙ ℂ (ComplexTangent.H (n+1)),A.ProperEmbedding (ProjectiveAtlas.standard n) F :=
  embedding_dimension b h

include b in
example {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] {p : Y → X}
    (hp : IsCoveringMap p) :
    genus A = 0 ↔ Nonempty ((Atlas.Lift.atlas A hp.isLocalHomeomorph).Biholo
      (ProjectiveAtlas.standard 1)) :=
  lemma_2_178_zero b hp
