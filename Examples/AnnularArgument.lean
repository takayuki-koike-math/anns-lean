import ANNS.ChapterII.AnnularLogIntegral

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open AnnularExponential ANNS.LineClass
open OrderedCech.TopologicalComparison.DegreeOne SmoothSingular
attribute [local instance] sigma_plane

-- The holomorphic boundary, circle integral and positive period use the same sign.
example (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f domain)
    (hn : ∀ z ∈ domain, f z ≠ 0) :
    loopValue (X := plane) positiveLoop ℂ
      (ordinaryPeriodCohomology centers 1 (negativeClass (unitOfFunction f hf hn))) =
      -((∮ z in C(0,1), deriv f z / f z) / period) := by
  rw [exercise_II_2_positive,exercise_II_2_integral]

-- In particular, the coordinate gives −1 on the counterclockwise loop.
example : loopValue (X := plane) positiveLoop ℂ
    (ordinaryPeriodCohomology centers 1 (negativeClass coordinate)) = -1 :=
  exercise_II_2_coordinate_form

-- An arbitrary continuous loop can be used to test the class.
example (f : HU) (p : Path origin origin) :
    loopValue (X := plane) p ℂ (ordinaryPeriodCohomology centers 1 (negativeClass f)) =
      -(AlgebraicTopology.winding (AlgebraicTopology.loopClass
        (phaseLoop (holomorphicMap f) p)) : ℂ) :=
  exercise_II_2_loop f p
