import ANNS.ChapterII.PlaneDolbeaultQuotient
import ANNS.ChapterII.PlaneHolomorphicSections

open ANNS.ChapterII ANNS.ChapterII.CauchyOperator ANNS.ChapterII.PlaneDolbeault
open CategoryTheory TopologicalSpace
open scoped ContDiff
noncomputable section

example (φ : ℂ → ℂ) (hs : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ContDiff ℝ ∞ (P φ) ∧ P φ 0 = 0 ∧ barred (P φ) = φ := exercise_II_1_i hs hk

variable (Ω : Opens ℂ)

example (U : Opens (TopCat.of Ω)) (g : U → ℂ) :
    g ∈ Set.range (value (U := U)) ↔
      DifferentiableOn ℂ (extFun g) (Set.range (coord (U := U))) :=
  holomorphic_sections g

example : (underlyingRow (scalars Ω).sheaf (row Ω)).ShortExact :=
  exercise_II_1_ii Ω

example : H1 Ω ≃ₗ[(scalars Ω).sheaf.obj.obj (Opposite.op ⊤)] quotient Ω :=
  exercise_II_1_iii Ω
