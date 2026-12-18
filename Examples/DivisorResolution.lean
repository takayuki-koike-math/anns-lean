import ANNS.ChapterIII.ProjectivePointLine
import ANNS.ChapterIII.ConeIndexTwo
import ANNS.ChapterIII.DivisorPullExistence
import ANNS.ChapterIII.LogResolution
import ANNS.ChapterIII.PrincipalizationInput
import ANNS.ChapterIII.DesingularizationInput
import ANNS.ChapterIII.PrincipalizationGradient

open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

-- III.2.66 and III.2.68. A point of the projective line and a non-Cartier prime on a cone.
#check AnalyticGeometry.PointOnLine.example_2_66
#check QuadraticCone.example_2_68
#check QuadraticCone.index_two
#check AnalyticGeometry.Cartier.Pullback.definition_2_70

-- Formula (168) starts with a log resolution. The next two results require existence inputs.
#check LogResolution.formula_168
#check theorem_2_71
#check remark_2_72

-- The local principalization input suffices for the hypothesis of III.2.57.
example (p : PrincipalizationInput) (n : ℕ) :
    ANNS.ChapterIII.Gradient.PrincipalResolution n :=
  GradientBridge.principal_resolution p n

#check GradientBridge.gradient_inequality
