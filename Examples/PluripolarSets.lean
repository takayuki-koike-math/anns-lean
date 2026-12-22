import ANNS.ChapterIII.PluripolarSets

open ANNS.ChapterIII.ComplexGeometry Set MeasureTheory
open ANNS.ChapterIII.ComplexGeometry.Atlas

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {E : Set X}

example (he : A.AnalyticSubset E) (hn : ∀ x, ∃ y ∈ connectedComponent x, y ∉ E) :
    A.LocallyCompletePluripolar E :=
  analytic_polar he hn

example (he : A.Pluripolar E) {a : Chart X} (ha : A.Admits a) :
    volume (coordsOn a E) = 0 :=
  he.null ha volume
