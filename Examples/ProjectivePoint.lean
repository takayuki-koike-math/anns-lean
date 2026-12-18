import ANNS.ChapterIII.ProjectivePoint

open CategoryTheory
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open PointOnLine LineDegree HolBundle

example : Cartier.toWeil manifold divisorP = Principal.single pointPrime := weil_point

example : Isomorphic bundleP (HolBundle.Line.dual taut) := to_dual

example : Nonempty (bundleP.sheaf ≅ Tautological.O (ProjectiveMetric.basis 1) 1) :=
  to_twist

example : Along.exponent pointPrime.val (Cartier.Twist.zeroFamily effective) = 1 :=
  simple_order
