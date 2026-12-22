import ANNS.ChapterIII.SmoothPlaneCurves

noncomputable section
open ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.PlaneCurve AnalyticGeometry.CurveIndex

variable {d : ℕ} (f : Equation d) (hd : 1 ≤ d)
  (hr : Intersection.Reduced f.weil) (hs : f.Nonsingular)

include hd in
example : IsConnected f.locus := f.connected hd hs

include hd in
example : genus (f.riemann hr hs) = (d-1)*(d-2)/2 :=
  (f.exercise_3_iii hd hr hs).2.2

include hd in
example (h : f.Simple) : genus (f.smoothAtlas h) = (d-1)*(d-2)/2 :=
  f.genus_simple hd h

example : genus (Diagonal.surface 2 (by decide)) = 0 := Diagonal.genus_eq 2 (by decide)

example : genus (Diagonal.surface 4 (by decide)) = 3 := Diagonal.genus_eq 4 (by decide)

example : genus Fermat.submanifold.atlas = 1 := Diagonal.fermat_genus

example : TranslationCurve.IsElliptic Fermat.submanifold.atlas := Diagonal.fermat_elliptic
