import ANNS.ChapterIII.AnalyticIntegrationCurrents

open TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry AnalyticGeometry.Integration
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
open scoped ComplexOrder

variable {R : LocRingSpC} {A : Set R.space} {p n : ℕ}
    (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

example (ha : AnalyticSubset R A) (hd : ∀ z,Dimension.localDim (subspace R A) z = 0) :
    ∃! T, IsIntegral h a C K A 0 T :=
  theorem_2_96_zero h a C K ha hd

example (bm : Resolution.DesingularizationInput) (ha : AnalyticSubset R A)
    (hd : ∀ z,Dimension.localDim (subspace R A) z = p) (hp : p ≤ n) :
    ∃ T : StrongDual ℂ (Test h a C K (p * 2)), Closed h a C K (p * 2) T ∧
      PositiveCurrent h a C K p T ∧ PureCurrent h a C K (n-p) (n-p) (p * 2) T := by
  obtain ⟨T,ht,_⟩ := theorem_2_96 h a C K bm ha hd hp
  exact ⟨T,ht.closed,ht.positive,ht.bidegree⟩

example (s : Source R A) (b : s.smooth.chart.atlas.Pure p) (ha : AnalyticSubset R A)
    (f : Test h a C K (p * 2)) :
    s.along h a b C f.val (trace_test h a C K ha f) = s.current h a b C K f :=
  s.along_test h a b C K ha f
