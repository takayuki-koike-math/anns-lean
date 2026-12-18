import ANNS.ChapterIII.PlaneDivisors

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Along AnalyticGeometry.Principal AnalyticGeometry.Fractions
open PlaneCusp
open scoped ENat

-- Point order and the multiplicity along the irreducible zero set use the same section.
example : VanishingOrder.pointOrder ((Family.ofSection plane equation).germ origin) = 2 ∧
    ord plane curve equation = 1 ∧
    Principal.divisor Node.A.manifold (liftUnit regular_equation) = single divisorC :=
  ⟨order_origin,order_curve,divisor_cusp⟩

example : Principal.divisor Node.A.manifold (liftUnit (monomial_regular 2 3)) =
    2 • single (axisPrime 0) + 3 • single (axisPrime 1) :=
  example_2_64_monomial

-- A negative Laurent exponent is a pole.
example : Pole (Principal.divisor Node.A.manifold (coordUnit 0 ^ (2 : ℤ) *
    coordUnit 1 ^ (-3 : ℤ))) (axisPrime 1) 3 :=
  (laurent_pole _ _ _).mpr (by norm_num)
