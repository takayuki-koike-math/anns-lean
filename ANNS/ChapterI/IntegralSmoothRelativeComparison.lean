module

public import ANNS.ChapterI.IntegralSimplicialSmallLocalComparison
public import ANNS.ChapterI.IntegralSimplicialUniversalCoefficients
public import ANNS.ChapterI.IntegralSubcomplexRelativeComparison
public import ANNS.ChapterI.SmoothSingularRelativeComparison

/-! # Divisible-coefficient comparison on actual relative open covers

All geometric subdivision operators are reused literally. Only the
coefficient algebra is extended from complex vectors to divisible groups.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Function
open scoped Simplicial

namespace ANNS.Integral.SmoothSingular
open ANNS.SmoothSingular ANNS.Integral.SimplicialCochains NativeCechForms

universe u v w z
variable (F : Type z) [AddCommGroup F] [DivisibleBy F ℤ]
    (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (W : Set M)
    {κ : Type w} (U : κ → Opens M) (hsub : ∀ i,(U i : Set M) ⊆ W)
    (hcover : ∀ x ∈ W,∃ i,x ∈ U i)

include hcover in
theorem ordinary_relative_small_bijective (q : ℕ) :
    Bijective (cohomologyPullback F
      (SSet.Subcomplex.homOfLE (ANNS.SmoothSingular.ordinary_cover_le_subset M W U hsub)) q) :=
  SimplicialSubcomplex.inclusion_bijective_of_preimage _ _ _ F q
    (cohomologyPullback_bijective_of_homology F _ q
      (SmallSingular.relative_inclusion_homology_bijective M W (fun i ↦ (U i : Set M))
        (fun i ↦ (U i).isOpen) hcover q))

include hcover in
theorem smooth_relative_small_bijective (q : ℕ) :
    Bijective (cohomologyPullback F
      (SSet.Subcomplex.homOfLE (ANNS.SmoothSingular.smooth_cover_le_subset E M W U hsub)) q) :=
  SimplicialSubcomplex.inclusion_bijective_of_preimage _ _ _ F q
    (cohomologyPullback_bijective_of_homology F _ q
      (SmoothSubdivision.relative_inclusion_homology_bijective E M W (fun i ↦ (U i : Set M))
        (fun i ↦ (U i).isOpen) hcover q))

include hcover hsub in
theorem ordinary_comparison_of_relative_cover
    (hloc : ∀ p (t : Fin (p+1) → κ) q,
      Bijective (cohomologyPullback F (ordinarySubsetMap (E := E) (intersection U t : Set M)) q)) (q : ℕ) :
    Bijective (cohomologyPullback F (ordinarySubsetMap (E := E) W) q) := by
  apply cohomologyPullback_bijective_of_restriction_square F
    (SSet.Subcomplex.homOfLE (ANNS.SmoothSingular.smooth_cover_le_subset E M W U hsub))
    (SSet.Subcomplex.homOfLE (ANNS.SmoothSingular.ordinary_cover_le_subset M W U hsub))
    (SimplicialOpen.smallComparison (subcomplex E M).ι U) (ordinarySubsetMap (E := E) W) rfl q
    (smooth_relative_small_bijective F E M W U hsub hcover q)
    (ordinary_relative_small_bijective F M W U hsub hcover q)
  exact SimplicialOpen.small_comparison_bijective F (subcomplex E M).ι U hloc q

end ANNS.Integral.SmoothSingular
