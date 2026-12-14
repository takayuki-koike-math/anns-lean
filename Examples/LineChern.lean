import ANNS.ChapterI.LineCanonical

/-! ANNS I.7.37. No countability or finite-complex hypothesis is needed. -/
noncomputable section
open ANNS ANNS.LineClass ANNS.SimplicialStars ANNS.CousinData

universe u
variable {X ι κ : Type u} [TopologicalSpace X]

example (h : Triangulable X) :
    BundleClasses X ℂˣ ℂ ≃ AlgebraicTopology.SingularCohomology X ℤ 2 :=
  firstChern h

example (T : Triangulation X ι) (S : Triangulation X κ) :
    remark_I_7_37 T = remark_I_7_37 S :=
  independent T S

example (T : Triangulation X ι) (L : Lines X) {c : Data (stars T)} {n : Cycles (stars T)}
    (h : mini_exercise_7_26 X ℂˣ ℂ L = c.ordinary) (hn : Rep c n) :
    T.ordinaryAbelianCechEquiv ℤ 2 (remark_I_7_37 T L) = toH n :=
  remark_I_7_37_apply T L h hn

example {P : Good X ι} [TopologicalSpace.MetrizableSpace X] (n : Cycles P) :
    ∃ a : Data P,Rep a n := LineClass.realize n
