module

public import ANNS.ChapterIII.IntersectionPicard
public import ANNS.ChapterIII.PicardTopologicalClass
public import ANNS.ChapterIII.ChernPullback

/-! # ANNS III.2.142. Compatibility of pullback with the topological line and its integral Chern class -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Cartier.Pullback OrderedCech.TopologicalComparison Picard
open ContinuousAtlas (lineAddEquiv pullLines)
open scoped ContinuousAtlas
variable (h : IsComplexSpace R) (k : IsComplexSpace T) (f : T ⟶ R)

theorem units_square :
    unitValues h ≫ ContinuousAtlas.continuousMap f.val.base (Additive ℂˣ) =
      FramePullback.onUnits (ringed f) ≫ (BaseMap.push f.val.base).map (unitValues k) := by
  ext U x
  exact Subtype.ext (funext fun p => Additive.toMul.injective (Units.ext
    (LocRingSpC.remark_3_95 f (V:=U.unop) p (Potentials.FlatLines.toUnit R x).val).symm))

theorem restrict_continuous (L : Classes R) :
    continuousCech k (restrictLine f L) = BaseMap.pullGlobal f.val.base
      (ContinuousAtlas.continuousMap f.val.base (Additive ℂˣ)) 1 (continuousCech h L) := by
  change globalCoeff (unitValues k) 1 (remark_3_104 _ (FramePullback.picMap (ringed f) L)) = _
  rw [FramePullback.natural]
  exact (BaseMap.pullGlobal_square _ (FramePullback.onUnits (ringed f)) _
    (unitValues h) (unitValues k) (units_square h k f) (remark_3_104 _ L)).symm

theorem restrict_forget (L : Classes R) :
    Picard.forget k (restrictLine f L) = pullLines f.val.base (Picard.forget h L) := by
  apply (lineAddEquiv T.space.toTopCat).injective
  rw [forget_cech,restrict_continuous h k f]
  rw [← forget_cech h L]
  exact ((lineAddEquiv T.space.toTopCat).apply_symm_apply _).symm

theorem restrict_chern (L : Classes R) :
    c1 k (restrictLine f L) = BaseMap.pullConstant f.val.base ℤ 2 (c1 h L) := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := k.hausdorff
  let _ := k.countable
  let _ := remark_2_30 h
  let _ := remark_2_30 k
  rw [c1_forget,c1_forget,restrict_forget h k f]
  exact (ContinuousAtlas.pull_class (X:=R.space.toTopCat) (Y:=T.space.toTopCat)
    f.val.base (Picard.forget h L)).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection