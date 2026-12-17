import ANNS.ChapterIII.ProjectiveDegrees

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open TopologicalSpace CategoryTheory CategoryTheory.Limits
open HolBundle Bidegree Bidegree.WithFrame

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


open LineDegree ProjectiveMetric

example : Isomorphic tangent (Tautological.twist (basis 1) 2) := tangent_twist

example (x : H2) : x = degree x • integralC1 hyperplane := positive_generator x

example (x : H2) : period x = (degree x : ℝ) := period_degree x

example (L : BundleOnLine) (h : L.data.Metric) :
    integralCurvature h = (degree (integralC1 L) : ℝ) := integralCurvature_degree h

example : period (integralC1 taut) = -1 ∧ period (integralC1 tangent) = 2 :=
  ⟨period_taut,period_tangent⟩

example (p : Space n) (u : H (n+1) ⧸ QuotientLine.kernelSpace p) :
    IsLeast (FubiniStudy.sq '' {v | (QuotientLine.kernelSpace p).mkQ v = u})
      (((QuotientLine.metric n).form p (QuotientLine.fiberEquiv p u)
        (QuotientLine.fiberEquiv p u)).re) :=
  QuotientLine.quotient_metric p u

example (i : Fin (n+1)) (z : H n) :
    Fundamental.Positive (QuotientLine.iTheta i z) :=
  QuotientLine.positive i z

example : (QuotientLine.metric n).IsPositive := QuotientLine.isPositive n

example : integralCurvature (L := hyperplane) (QuotientLine.metric 1) = 1 :=
  QuotientLine.integral_one
