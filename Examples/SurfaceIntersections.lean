import ANNS.ChapterIII.SurfaceIntersections

noncomputable section

open Set ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.AnalyticGeometry Intersection CurveIndex
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {R : LocRingSpC} {Z : Set R.space} (c : Curve R Z)
    (h : IsComplexManifold R) (b : PureDim R 2) (r : Sources R Z)

example {D : Weil.Divisor R} (d : Intersection.Reduced D)
    (t : Transverse R Z (Weil.support D)) :
    (Z ∩ Weil.support D).Finite ∧ number c h b r (lineOf h D) = ((Z ∩ Weil.support D).ncard : ℤ) :=
  proposition_2_143 c h b r t d

example {D : Weil.Divisor R} (d : Weil.Effective D)
    (t : Transverse R Z (Weil.support D)) :
    ∃ I : Finset R.space, (I : Set R.space) = Z ∩ Weil.support D ∧
      number c h b r (lineOf h D) = ∑ x ∈ I, (weight D x : ℤ) := weighted c h b r d t

example (s : Resolver R) (D : Cycle R) (E F : Weil.Divisor R) :
    pair h b s D (E - F) = pair h b s D E - pair h b s D F :=
  map_sub (pair h b s D) E F

example (s s' : Resolver R) (D E : Cycle R)
    (t : Transverse R (Weil.support D.val) (Weil.support E.val)) :
    pair h b s D E.val = pair h b s' E D.val := transverse_symmetry h b s D E t s'
