import ANNS.ChapterIII.CurveResolutionComparison

noncomputable section
open Set ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.AnalyticGeometry Intersection CurveIndex
open scoped Classical

variable {R : LocRingSpC} {Z : Set R.space} (c : Curve R Z)
    (h : IsComplexManifold R) (b : PureDim R 2)

-- This version requires no choice of resolutions.
example {D : Weil.Divisor R} (d : Intersection.Reduced D)
    (t : Transverse R Z (Weil.support D)) :
    (Z ∩ Weil.support D).Finite ∧
      curveDegree c h b (lineOf h D) = ((Z ∩ Weil.support D).ncard : ℤ) :=
  transverse_count h b c t d

example (r : Sources R Z) : curveDegree c h b = number c h b r :=
  curveDegree_eq h b c r

example (D : Weil.Divisor R) :
    divisorPair h b (curveCycle c h b) D = curveDegree c h b (lineOf h D) :=
  divisorPair_curve h b c D

example (r r' : Resolver R) : pair h b r = pair h b r' :=
  pair_independent h b r r'
