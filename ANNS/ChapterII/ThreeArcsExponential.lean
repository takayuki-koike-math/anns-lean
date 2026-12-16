module

public import ANNS.ChapterII.ThreeArcsRefinedPeriod

/-! # ANNS Exercises II.2–3. An explicit representative of the annular exponential boundary on any refinement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.ThreeArcs

open ANNS.LineClass ANNS.AlgebraicTopology TopologicalComparison Comparison AnnularExponential
attribute [local instance] has_ext
variable {ι κ : Type} {W : ι → Opens X} {R : κ → Opens X}

/-- The sign convention of Appendix pp.883–886 appears in the first edge.
The other two edge values are zero. -/
def exponentialClass (r : Refinement V W) (f : HU) : Hc (GX X ℤ) W 1 :=
  onH (GX X ℤ).obj r 1 (cls
    (-winding (loopClass (basedPhase (around (holomorphicMap f))
      (around_closed (holomorphicMap f))))) 0 0)

theorem exponentialPeriod (r : Refinement V W) (hw : iSup W = ⊤) (f : HU) :
    refinedPeriod r hw ℤ (exponentialClass r f) = positive (delta f) := by
  rw [exponentialClass,refinedPeriod_sum,exercise_II_2_i,add_zero,add_zero]

theorem exponential_compare (r : Refinement V W) (hw : iSup W = ⊤) (f : HU) :
    kappa (GX X ℤ) 1 hw (exponentialClass r f) =
      BaseMap.pullConstant innerMap ℤ 1 (delta f) := by
  apply (sheafPeriod ℤ).injective
  rw [← refinedPeriod_eq r,exponentialPeriod,inner_positive]

theorem exponential_refine (r : Refinement V W) (s : Refinement V R) (t : Refinement W R)
    (hw : iSup W = ⊤) (hr : iSup R = ⊤) (f : HU) :
    onH (GX X ℤ).obj t 1 (exponentialClass r f) = exponentialClass s f := by
  apply (refinedPeriod s hr ℤ).injective
  rw [refinedPeriod_further r s t hw hr,exponentialPeriod,exponentialPeriod]

theorem coordinate_representative (r : Refinement V W) (hw : iSup W = ⊤) :
    exponentialClass r coordinate = onH (GX X ℤ).obj r 1 (cls (-1) 0 0) := by
  apply (refinedPeriod r hw ℤ).injective
  rw [exponentialPeriod,exercise_II_2_ii_boundary,refinedPeriod_sum,add_zero,add_zero]

theorem coordinate_nonzero (r : Refinement V W) (hw : iSup W = ⊤) :
    exponentialClass r coordinate ≠ 0 := by
  intro h
  have e := (exponentialPeriod r hw coordinate).trans exercise_II_2_ii_boundary
  rw [h,map_zero] at e
  norm_num at e

end ANNS.ChapterII.OrderedCech.ThreeArcs
