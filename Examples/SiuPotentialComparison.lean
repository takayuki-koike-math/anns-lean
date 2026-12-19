import ANNS.ChapterIII.SiuPotentialComparison

open TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Integration Integration.Source Siu Atlas.Potential

variable {R : LocRingSpC} {n : ℕ} {h : IsComplexManifold R}
    {a : h.chart.atlas.Pure n} {C : Centers h a} {K : CompactExhaustion R.space}
    {T : Siu.Current h a C K} {S : Global h.chart.atlas}

example (hu : Siu.Positive h a C K T) : ∃! P,Represents h a C K T P :=
  unique_potential hu

example (input : Resolution.DesingularizationInput)
    (hi : AnalyticInput h a C K) (hu : Siu.Positive h a C K T) :
    ∃! D,IsDecomposition h a C K T D :=
  (theorem_2_103_of_analyticity input hi hu).decomposition

example {a : h.chart.atlas.Pure 1} {C : Centers h a} {T : Siu.Current h a C K}
    (hu : Siu.Positive h a C K T) :
    ∃! D,IsDecomposition h a C K T D :=
  (theorem_2_103_curve hu).decomposition
