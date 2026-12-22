import ANNS.ChapterIII.LogarithmicPoles

open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry Plurisubharmonic.Space
open ComplexGeometry.AnalyticGeometry.Potentials

example {R : LocRingSpC} (h : IsComplexSpace R) {m : ℕ} [NeZero m]
    (s : Fin m → Sections R.space ⊤) : PshOn (base h) (logSections R s) univ :=
  mini_exercise_2_89 h s

example {R : LocRingSpC} (s : Fin 2 → Sections R.space ⊤) (x : R.space) :
    logSections R s x = ⊥ ↔ ∀ i,atPointValue R x (s i) = 0 :=
  logSections_pole
