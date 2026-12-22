import ANNSUedaBridge.HermanEdgeTolerance
open Filter
open ANNS.ChapterIII.Dynamics.Herman ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {A d M N : ℝ} {F G : ℂ → ℂ}

example (l : 0 < A) (a : Edges A d M F) (b : Edges A d M G) (m : M ≤ 1/16) :
    ∃ P, RealCorrection A M F G P := Edges.correction l a b m

example (l : 1 ≤ A) (p : 0 ≤ d) (j : EdgeJet d 4 M F)
    (v : Slopes N) (m : edgeMass N M ≤ 1/16) :
    ∃ P, RealCorrection A (edgeMass N M) (wallBar A d F) (wallDz A d F) P :=
  edge_correction l p j v m

example :
    ∃ N M : ℝ, Slopes N ∧ 0 < M ∧ M ≤ 1/1000000 ∧ 8*edgeMass N M ≤ 1/1000000 ∧
      ∀ A d F, 1 ≤ A → 0 ≤ d → EdgeJet d 4 M F →
      ∃ P, RealCorrection A (edgeMass N M) (wallBar A d F) (wallDz A d F) P :=
  universal_correction
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.vertical
#print axioms ANNS.ChapterIII.Dynamics.Herman.vertical_mode
#print axioms ANNS.ChapterIII.Dynamics.Herman.vertical_bounded
#print axioms ANNS.ChapterIII.Dynamics.Herman.vertical_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.vertical_top
#print axioms ANNS.ChapterIII.Dynamics.Herman.vertical_response
#print axioms ANNS.ChapterIII.Dynamics.Herman.response_add
#print axioms ANNS.ChapterIII.Dynamics.Herman.Edges
#print axioms ANNS.ChapterIII.Dynamics.Herman.Edges.free
#print axioms ANNS.ChapterIII.Dynamics.Herman.Edges.solve
#print axioms ANNS.ChapterIII.Dynamics.Herman.vertical_product
#print axioms ANNS.ChapterIII.Dynamics.Herman.edge_identity
#print axioms ANNS.ChapterIII.Dynamics.Herman.Edges.charge
#print axioms ANNS.ChapterIII.Dynamics.Herman.Edges.responses
#print axioms ANNS.ChapterIII.Dynamics.Herman.Edges.system
#print axioms ANNS.ChapterIII.Dynamics.Herman.Edges.correction
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeJet
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeJet.trim
#print axioms ANNS.ChapterIII.Dynamics.Herman.edge_ball
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeJet.derivative
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeJet.slice_deriv
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeJet.slice_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeJet.slice
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeWeight
#print axioms ANNS.ChapterIII.Dynamics.Herman.taper
#print axioms ANNS.ChapterIII.Dynamics.Herman.topWeight
#print axioms ANNS.ChapterIII.Dynamics.Herman.botWeight
#print axioms ANNS.ChapterIII.Dynamics.Herman.taper_cont
#print axioms ANNS.ChapterIII.Dynamics.Herman.taper_off
#print axioms ANNS.ChapterIII.Dynamics.Herman.weights_inside
#print axioms ANNS.ChapterIII.Dynamics.Herman.weights_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.top_width
#print axioms ANNS.ChapterIII.Dynamics.Herman.bot_width
#print axioms ANNS.ChapterIII.Dynamics.Herman.top_weight
#print axioms ANNS.ChapterIII.Dynamics.Herman.bot_weight
#print axioms ANNS.ChapterIII.Dynamics.Herman.cutSlice
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeWeight.estimate
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeWeight.row
#print axioms ANNS.ChapterIII.Dynamics.Herman.edgeRow
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeWeight.continuous
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeWeight.patch
#print axioms ANNS.ChapterIII.Dynamics.Herman.upperPiece
#print axioms ANNS.ChapterIII.Dynamics.Herman.lowerPiece
#print axioms ANNS.ChapterIII.Dynamics.Herman.wallPiece
#print axioms ANNS.ChapterIII.Dynamics.Herman.edgeMass
#print axioms ANNS.ChapterIII.Dynamics.Herman.edge_source
#print axioms ANNS.ChapterIII.Dynamics.Herman.wallBar
#print axioms ANNS.ChapterIII.Dynamics.Herman.wallDz
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes.edge_data
#print axioms ANNS.ChapterIII.Dynamics.Herman.edge_correction
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes.edge_tolerance
#print axioms ANNS.ChapterIII.Dynamics.Herman.universal_correction
