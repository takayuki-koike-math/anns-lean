import ANNS.ChapterIII.TriplePointCounterexample

open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII Set TopologicalSpace
open ComplexGeometry ComplexGeometry.AnalyticGeometry.Potentials Plurisubharmonic
open Plurisubharmonic.Space

example : PshOn (base Triple.space) (Plane.ofReal Triple.valueFn) univ ∧
    PshOn (base Triple.space) (Plane.ofReal (-Triple.valueFn)) univ ∧
    ¬ Extends (base Triple.space) ph Triple.valueFn Triple.origin :=
  ⟨Triple.psh_both.1, Triple.psh_both.2, Triple.no_pluriharmonic⟩

example : ¬ CkAt (base Triple.space) 1 Triple.valueFn Triple.origin := Triple.no_C1

example {R : LocRingSpC} (h : IsComplexSpace R) (hr : Reduced R)
    (x : R.space) (hx : NonSingularAt R x) (f : R.space → ℝ)
    (hp : PshAt (base h) (Plane.ofReal f) x) (hn : PshAt (base h) (Plane.ofReal (-f)) x) :
    Extends (base h) ph f x :=
  ph_regular hr hx hp hn
