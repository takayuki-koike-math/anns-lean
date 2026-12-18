import ANNS.ChapterIII.ComplexMaximumPrinciple

open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII Set TopologicalSpace
open ComplexGeometry ComplexGeometry.AnalyticGeometry.Potentials Plurisubharmonic.Space

example {R : LocRingSpC} (h : IsComplexSpace R) (u : R.space → WithBot ℝ)
    (hu : PshOn (base h) u univ) (p : R.space) (hp : IsLocalMax u p) :
    ∃ W : Opens R.space,p ∈ W ∧ ∀ y ∈ W,u y = u p :=
  lemma_2_90 hu hp

example {R : LocRingSpC} [CompactSpace R.space] [ConnectedSpace R.space]
    (h : IsComplexSpace R) {u : R.space → WithBot ℝ} (hu : PshOn (base h) u univ) :
    ∃ M : WithBot ℝ,∀ y,u y = M :=
  lemma_2_91 hu
