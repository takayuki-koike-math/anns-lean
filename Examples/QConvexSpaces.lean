import ANNS.ChapterIII.QConvexSpaces

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open ANNS.ChapterII.Ringed ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Exhaustion QConvexity
open scoped Classical

variable {R : LocRingSpC} (a : IsComplexSpace R) {n q : ℕ}

example (p : 1 ≤ q) : QConvex a .weak q ↔ QComplete a .weak q :=
  weak_iff a p

example [CompactSpace R.space] (p : 1 ≤ q) : QComplete a .weak q :=
  compact_weak a p

example [CompactSpace R.space] (h : 0 < Dimension.dim R) : ¬ QComplete a .strong 1 :=
  compact_positive a h

example (r : ℝ) : QComplete (OkaSpace.euclidean (euclideanBall n r)) .strong 1 :=
  strong_ball_q n r le_rfl

example (m : IsComplexManifold R) (d : m.chart.atlas.Pure n)
    (h : QComplete (example_2_31_i m) .weak 1)
    (g : Fundamental.Metric d) (hg : g.Kahler) :
    letI := m.hausdorff
    ∃ G : Fundamental.Metric d, G.Complete ∧ G.Kahler :=
  lemma_2_153 m d h g hg

example [PreconnectedSpace R.space] [NoncompactSpace R.space]
    (m : IsComplexManifold R) (d : m.chart.atlas.Pure n) (p : 1 ≤ n) :
    QComplete (example_2_31_i m) .strong n :=
  RealModel.strong_n m d p
