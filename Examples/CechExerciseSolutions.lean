import ANNS.ChapterII.DolbeaultAnalytic
import ANNS.ChapterII.ThreeArcsGenerator

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext sections_additive

section
open PlaneDolbeault
variable (Ω : Opens ℂ)

-- Exercise II.1. The inverse takes a representative of the quotient to its boundary.
example (g : (globals Ω).obj (A Ω)) :
    (exercise_II_1_iii_analytic Ω).symm (Submodule.Quotient.mk g) =
      connectingS (exercise_II_1_ii_analytic Ω) 0 (formZero Ω g) :=
  inverse_analytic Ω g

end

section
open ThreeArcs
variable {G : Type} [AddCommGroup G]

-- Exercise II.3. The sum is a complete invariant of the ordered 1-cocycle.
example (a b c a' b' c' : G) :
    cls a b c = cls a' b' c' ↔ a + b + c = a' + b' + c' := by
  rw [← (exercise_II_3_sum G).injective.eq_iff,exercise_II_3_sum_apply,
    exercise_II_3_sum_apply]

-- Restrict the annulus boundary of the coordinate to this very circle.
example : BaseMap.pullConstant innerMap ℤ 1 (AnnularExponential.delta AnnularExponential.coordinate) =
    -generatorClass := inner_coordinate

end
