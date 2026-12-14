module

public import ANNS.ChapterI.IntegralSmoothRelativeComparison
public import ANNS.ChapterI.SmoothSingularEuclideanOpenComparison

/-! # Divisible-coefficient smooth/ordinary comparison on every Euclidean open set -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Set
open scoped Simplicial

namespace ANNS.Integral.SmoothSingular
open ANNS.SmoothSingular ANNS.Integral.SimplicialCochains

universe u v
variable (F : Type v) [AddCommGroup F] [DivisibleBy F ℤ]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convex_ordinary_restriction_bijective_all (U : Set E) (hU : Convex ℝ U) (q : ℕ) :
    Function.Bijective (cohomologyPullback F (ordinarySubsetMap (E := E) U) q) := by
  by_cases hne : U.Nonempty
  · exact cohomologyPullback_bijective_of_homology F _ q
      (ANNS.SmoothSingular.convex_ordinary_homology_bijective U hU hne q)
  · have he : U=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst U
    exact (cohomologyIso F (emptyOrdinaryIso E E) q).bijective

theorem euclidean_open_ordinary_restriction_bijective (W : Opens E) (q : ℕ) :
    Function.Bijective (cohomologyPullback F (ordinarySubsetMap (E := E) (W : Set E)) q) :=
  ordinary_comparison_of_relative_cover F E E W (OpenBallCover.cover W)
    (OpenBallCover.cover_subset W) (OpenBallCover.covers W)
    (fun p t k ↦ convex_ordinary_restriction_bijective_all F _
      (OpenBallCover.intersection_convex W p t) k) q

end ANNS.Integral.SmoothSingular
