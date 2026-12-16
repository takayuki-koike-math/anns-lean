module

public import ANNS.ChapterII.FramePullbackPicard
public import ANNS.ChapterII.CechBaseComparison
public import ANNS.ChapterII.CechFirstGlobal

/-! # ANNS II.3.99, II.3.103–104. The contravariant Picard functor and degree-one sheaf cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FramePullback

open Modules Descent Descent.Frame RankDescent PullbackStalk Twist.LocalCoordinates
open scoped TensorProduct Classical
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N : Modules.Mod Y} {U V T D : Opens Y} {W : Opens X} {r s : ℕ}
    {I : Type u} [Fintype I]

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext

def picard : RingedSpace.{u}ᵒᵖ ⥤ AddCommGrpCat.{u+1} where
  obj X := AddCommGrpCat.of (Pic X.unop)
  map f := AddCommGrpCat.ofHom (picMap f.unop)
  map_id _ := AddCommGrpCat.ext picMap_id
  map_comp f g := AddCommGrpCat.ext (picMap_comp g.unop f.unop)

theorem pull_trivial_iff (h : Modules.Invertible M) :
    Nonempty ((inverse f).obj M ≅ InternalHom.scalars X) ↔ picMap f (lineClass M h) = 0 := by
  rw [picMap_apply,← class_eq_iff (invertible f h) (unit_invertible X),unit_class]

def derived (X : RingedSpace.{u}) : Pic X ≃+ Hs (units X) 1 := by
  have := global_degree_one_iso (units X)
  exact (remark_3_104 X).trans (AddEquiv.ofBijective (globalMap (units X) 1).hom
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance))

theorem derived_apply (p : Pic Y) :
    derived Y p = globalMap (units Y) 1 (remark_3_104 Y p) := rfl

theorem derived_natural (p : Pic Y) :
    derived X (picMap f p) = BaseMap.pullSheaf f.hom.base (onUnits f) 1 (derived Y p) := by
  rw [derived_apply,derived_apply,natural,BaseMap.pullSheaf_global]

theorem derived_line (h : Modules.Invertible M) :
    derived X (lineClass ((inverse f).obj M) (invertible f h)) =
      BaseMap.pullSheaf f.hom.base (onUnits f) 1 (derived Y (lineClass M h)) := by
  rw [← picMap_apply,derived_natural]

end ANNS.ChapterII.Ringed.FramePullback
