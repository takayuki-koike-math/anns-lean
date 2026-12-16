module

public import ANNS.ChapterII.GeometricPicChange
public import ANNS.ChapterII.GeometricPicContinuous
public import ANNS.ChapterII.FlatChernNatural

/-! # ANNS II.3.104. The pullback of an invertible sheaf and the topological pullback of the complex line. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricPic

open Descent Modules
open InternalHom (space)
open GeometricDescent (atPoint smoothRing)
open OrderedCech OrderedCech.Comparison
open Transition (UnitGroup)
open scoped Manifold ContDiff Classical
attribute [local instance] has_ext
variable {S : TopCat.{0}} {B : Functions S} {U V : Opens S} {P : AddLocal S UnitGroup}

open FramePullback (onUnits picMap)
open ContinuousAtlas
open OrderedCech.TopologicalComparison
variable {T : TopCat.{0}} (f : T ⟶ S)

namespace Continuous

def morphism : CT T ⟶ CT S :=
  induce (B := Functions.continuous S) (C := Functions.continuous T) f
    (fun _ _ h ↦ ContinuousAt.comp h (f.hom.continuous.continuousAt))

theorem units_square :
    (continuous_matches S).sheafIso.hom ≫ continuousMap f UnitGroup =
      onUnits (morphism f) ≫ (BaseMap.push f).map (continuous_matches T).sheafIso.hom := by
  ext U z
  apply Subtype.ext
  funext x
  exact Additive.toMul.injective (Units.ext rfl)

theorem pull_cech (p : Pic (CT S)) :
    remark_3_104_continuous T (picMap (morphism f) p) =
      BaseMap.pullGlobal f (continuousMap f UnitGroup) 1 (remark_3_104_continuous S p) :=
  (continuous_matches S).pull_cech (continuous_matches T) (morphism f)
    (continuousMap f UnitGroup) (units_square f) p

theorem lines_natural (p : Pic (CT S)) :
    continuousLines T (picMap (morphism f) p) = pullLines f (continuousLines S p) := by
  apply (lineAddEquiv T).injective
  rw [continuousLines,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,pull_cech]
  change _ = lineAddEquiv T ((lineAddEquiv T).symm
    (BaseMap.pullGlobal f (continuousMap f UnitGroup) 1 (lineAddEquiv S (continuousLines S p))))
  rw [AddEquiv.apply_symm_apply,continuousLines,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]

theorem picMap_atlas (c : CousinData.Presentation S ℂˣ ℂ) :
    picMap (morphism f) (ofData (atlas c)) = ofData (atlas (pullBundle f c)) := by
  apply (continuousLines T).injective
  rw [lines_natural,continuousLines_atlas,continuousLines_atlas,pullLines_apply]

variable [T2Space T] [ParacompactSpace T] [T2Space S] [ParacompactSpace S]

theorem chern_natural (p : Pic (CT S)) :
    chern T (picMap (morphism f) p) = BaseMap.pullConstant f ℤ 2 (chern S p) := by
  rw [chern_lines,chern_lines,lines_natural,pull_class]

theorem homotopy {f g : T ⟶ S} (hT : LocallyContractibleSpace T)
    (h : TopCat.Homotopy f g) (p : Pic (CT S)) :
    picMap (morphism f) p = picMap (morphism g) p := by
  apply (continuousLines T).injective
  rw [lines_natural,lines_natural,pullLines_homotopic hT h]
end Continuous

end ANNS.ChapterII.Ringed.GeometricPic
