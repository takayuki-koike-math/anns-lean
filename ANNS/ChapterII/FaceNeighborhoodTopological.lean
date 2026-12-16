module

public import ANNS.ChapterII.FaceNeighborhoodSquare
public import ANNS.ChapterII.FlatChernNatural

/-! # ANNS II.3.117. Uniqueness for the underlying continuous line bundle, with the Chern class formula. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars ANNS.AlgebraicTopology ANNS.LineClass
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas
open scoped ContinuousAtlas
attribute [local instance] has_ext enough
variable {X : TopCat.{0}} {ι : Type} {Z : Set X} (T : Triangulation X ι)
    {N : Opens X} (r : StrongRetraction Z N)

local instance subsetLines (Y : Type) [TopologicalSpace Y] : AddCommGroup (Lines Y) :=
  lineGroup (TopCat.of Y)

def lines : Lines (TopCat.of N) ≃+ Lines (TopCat.of Z) where
  toFun := pullLines r.i
  invFun := pullLines r.p
  left_inv x := by
    have := metric T
    let : MetricSpace X := metrizableSpaceMetric X
    have := open_lc T N
    rw [← pullLines_comp,pullLines_homotopic
      StronglyLocallyContractibleSpace.locallyContractible r.p_i,pullLines_id]
  right_inv x := by rw [← pullLines_comp,r.i_p,pullLines_id]
  map_add' _ _ := map_add (pullLines r.i) _ _

theorem lines_apply (L : Lines (TopCat.of N)) : lines T r L = pullLines r.i L := rfl

theorem lines_symm (L : Lines (TopCat.of Z)) : (lines T r).symm L = pullLines r.p L := rfl

def chernClass (Y : Set X) (L : Lines (TopCat.of Y)) :
    SingularCohomology Y ℤ 2 := by
  have := metric T
  let : MetricSpace X := metrizableSpaceMetric X
  exact singularClass (TopCat.of Y) L

theorem restrict_chern (L : Lines (TopCat.of N)) :
    chernClass T Z (lines T r L) =
      r.singular ℤ 2 (chernClass T N L) := by
  have := metric T
  let : MetricSpace X := metrizableSpaceMetric X
  exact singularClass_pull r.i L

theorem extend_chern (L : Lines (TopCat.of Z)) :
    chernClass T N ((lines T r).symm L) =
      (r.singular ℤ 2).symm (chernClass T Z L) := by
  have := metric T
  let : MetricSpace X := metrizableSpaceMetric X
  exact singularClass_pull r.p L

end ANNS.ChapterII.FaceNeighborhood
