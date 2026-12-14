module

public import ANNS.ChapterI.SimplicialSmallLocalComparison
public import ANNS.ChapterI.SmoothSubdivisionRelativeCover
public import ANNS.ChapterI.SubcomplexRelativeComparison

/-! # Smooth/ordinary comparison from a relative open cover

Local all-degree comparison on the finite intersections implies actual
smooth/ordinary comparison on the covered subset. The small-chain
comparisons used in the proof are the constructed affine subdivisions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Function
open scoped Simplicial

namespace ANNS.SmoothSingular
open SimplicialCochains NativeCechForms

universe u v w
variable (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (W : Set M)
    {κ : Type w} (U : κ → Opens M) (hsub : ∀ i,(U i : Set M) ⊆ W)

include hsub in
theorem ordinary_cover_le_subset :
    SmallSingular.cover M (fun i ↦ (U i : Set M)) ≤ SmallSingular.inSubset M W := by
  apply iSup_le
  intro i
  exact SmallSingular.inSubset_mono M (hsub i)

include hsub in
theorem smooth_cover_le_subset : SmoothSubdivision.cover E M (fun i ↦ (U i : Set M)) ≤ inSubset E M W := by
  intro a s hs
  exact ordinary_cover_le_subset M W U hsub a hs

variable (hcover : ∀ x ∈ W,∃ i,x ∈ U i)

include hcover in
theorem ordinary_relative_small_bijective (q : ℕ) :
    Bijective (cohomologyPullback ℂ
      (SSet.Subcomplex.homOfLE (ordinary_cover_le_subset M W U hsub)) q) :=
  SimplicialSubcomplex.inclusion_bijective_of_preimage _ _ _ ℂ q
    (SmallSingular.relative_restriction_bijective M W (fun i ↦ (U i : Set M))
      (fun i ↦ (U i).isOpen) hcover ℂ q)

include hcover in
theorem smooth_relative_small_bijective (q : ℕ) :
    Bijective (cohomologyPullback ℂ
      (SSet.Subcomplex.homOfLE (smooth_cover_le_subset E M W U hsub)) q) :=
  SimplicialSubcomplex.inclusion_bijective_of_preimage _ _ _ ℂ q
    (SmoothSubdivision.relative_restriction_bijective E M W (fun i ↦ (U i : Set M))
      (fun i ↦ (U i).isOpen) hcover ℂ q)

include hcover hsub in
theorem ordinary_comparison_of_relative_cover
    (hloc : ∀ p (t : Fin (p+1) → κ) q,
      Bijective (cohomologyPullback ℂ (ordinarySubsetMap (E := E) (intersection U t : Set M)) q)) (q : ℕ) :
    Bijective (cohomologyPullback ℂ (ordinarySubsetMap (E := E) W) q) := by
  apply cohomologyPullback_bijective_of_restriction_square ℂ
    (SSet.Subcomplex.homOfLE (smooth_cover_le_subset E M W U hsub))
    (SSet.Subcomplex.homOfLE (ordinary_cover_le_subset M W U hsub))
    (SimplicialOpen.smallComparison (subcomplex E M).ι U) (ordinarySubsetMap (E := E) W) rfl q
    (smooth_relative_small_bijective E M W U hsub hcover q)
    (ordinary_relative_small_bijective M W U hsub hcover q)
  exact SimplicialOpen.small_comparison_bijective (subcomplex E M).ι U hloc q

end ANNS.SmoothSingular
