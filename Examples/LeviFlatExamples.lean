import ANNS.ChapterIII.LeviFlatExamples

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ANNS.ChapterII.Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open GrauertTorus QConvexity

noncomputable section

example (θ c : ℝ) : LeviLeaf.Flat (torusAtlas θ) (level c) :=
  level_flat θ c

example {θ : ℝ} (i : Irrational θ) :
    QComplete (example_2_31_i (manifold θ 0 1)) .weak 1 ∧ ¬ SteinSpace (space θ 0 1) :=
  ⟨weak θ zero_lt_one (by norm_num), not_stein i zero_lt_one (by norm_num)⟩

example {θ : ℝ} (i : Irrational θ) (c : ℝ) :
    ∀ x ∈ level c, LeviLeaf.DenseLeaf (torusAtlas θ) (level c) x :=
  dense_leaf i c

example {X : LocRingSpC} [CompactSpace X.space] [ConnectedSpace X.space]
    (h : IsComplexSpace X) (r : Reduced X) (P : SpaceBundle.Object X 1)
    (d : SpaceBundle.Flat.definition_2_123 X P.sections 1) :
    letI := FlatLine.action P.sections
    Module.finrank ℂ (FlatLine.group P.sections) = 1 ↔ P.Isomorphic h (FlatLine.productLine h) :=
  (FlatLine.lemma_2_197 h r P d).2.2
