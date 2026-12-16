module

public import ANNS.ChapterII.FaceNeighborhoodTopological
public import ANNS.ChapterII.FaceNeighborhoodCompatibility
public import ANNS.ChapterII.GeometricPicTopological

/-! # ANNS II.3.117. Extend continuous invertible sheaves and compare with the original flat bundle construction. -/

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
attribute [local instance] has_ext enough subsetLines
variable {X : TopCat.{0}} {ι : Type} {Z : Set X} (T : Triangulation X ι)
    {N : Opens X} (r : StrongRetraction Z N)
open Ringed Ringed.Descent Ringed.GeometricPic.Continuous Ringed.FramePullback
open CousinData CousinData.Flat Transition.FlatClass.Extension

def pic : Pic (CT (TopCat.of N)) ≃+ Pic (CT (TopCat.of Z)) :=
  (continuousLines (TopCat.of N)).trans
    ((lines T r).trans (continuousLines (TopCat.of Z)).symm)

theorem pic_apply (P : Pic (CT (TopCat.of N))) :
    pic T r P = picMap (morphism r.i) P := by
  apply (continuousLines (TopCat.of Z)).injective
  rw [pic,AddEquiv.trans_apply,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,
    lines_apply,lines_natural]
  rfl

theorem pic_symm (P : Pic (CT (TopCat.of Z))) :
    (pic T r).symm P = picMap (morphism r.p) P := by
  apply (continuousLines (TopCat.of N)).injective
  change (continuousLines (TopCat.of N)) ((continuousLines (TopCat.of N)).symm
    ((lines T r).symm (continuousLines (TopCat.of Z) P))) = _
  rw [AddEquiv.apply_symm_apply,lines_symm]
  exact (lines_natural r.p P).symm

include T in
theorem pic_iff (P Q : Pic (CT (TopCat.of N))) :
    picMap (morphism r.i) P = picMap (morphism r.i) Q ↔ P = Q := by
  rw [← pic_apply T r,← pic_apply T r,(pic T r).injective.eq_iff]

theorem pic_flat (L : Presented (TopCat.of Z) ℂˣ ℂ) :
    (pic T r).symm (ofData (atlas L.space)) =
      ofData (atlas (byRetraction r.retract L).space) := by
  rw [pic_symm,picMap_atlas]
  rfl

theorem lines_flat (L : Presented (TopCat.of Z) ℂˣ ℂ) :
    (lines T r).symm (bundleClass L.space) =
      bundleClass (byRetraction r.retract L).space := by
  rw [lines_symm,pullLines_apply]
  rfl

end ANNS.ChapterII.FaceNeighborhood
