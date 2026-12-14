import ANNS.ChapterI.SmoothSingularArbitraryCoefficients
import ANNS.ChapterI.IntegralTriangulatedCech
import Mathlib.Data.ZMod.Basic

open CategoryTheory
open scoped Manifold ContDiff

/- The comparison includes non-divisible torsion coefficients. -/
example (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] (q : ℕ) :
    Function.Bijective (ANNS.Integral.SimplicialCochains.cohomologyPullback
      (ZMod 2) (ANNS.SmoothSingular.subcomplex E M).ι q) :=
  ANNS.Integral.SmoothSingular.arbitrary_restriction_bijective (ZMod 2) E M q

/- No comparison input is needed beyond an actual triangulation. -/
example {X ι : Type} [TopologicalSpace X]
    (T : ANNS.SimplicialStars.Triangulation X ι) (G : Type) [AddCommGroup G] (q : ℕ) :
    Nonempty (ANNS.AlgebraicTopology.SingularCohomology X G q ≃ₗ[ℤ]
      ANNS.Integral.CechComplexCoefficients.Cohomology T.openStar G q) :=
  ⟨T.ordinaryAbelianCechEquiv G q⟩
