module

public import ANNS.ChapterII.ConstantModulesPresheaf

/-! # ANNS II.3.58, II.3.66. The underlying fixed-ring sheaf, fully faithful from local surjectivity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.ConstantRing

universe u
variable {X : TopCat.{u}} {A : Type u} [Ring A]
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : constRing X A ⟶ R.obj)

abbrev underlying (M : SheafOfModules.{u} R) :=
  (PresheafOfModules.restrictScalars α).obj M.val

/-- Keep the same section groups and restrict each scalar action to constant sections. -/
def functor : SheafOfModules.{u} R ⥤ modules X A where
  obj M := ⟨presheaf (underlying α M), (isSheaf_iff _).mpr M.isSheaf⟩
  map f := ⟨ofHom ((PresheafOfModules.restrictScalars α).map f.val)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem action (M : SheafOfModules.{u} R) (U : Opens X)
    (a : A) (s : ((functor α).obj M).obj.obj (op U)) :
    a • s = α.app (op U) a • (show M.val.obj (op U) from s) := rfl

instance faithful : (functor α).Faithful where
  map_injective {X Y} f g h := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    have ht := congrArg (fun k ↦ k.hom.app U) h
    have hh := ConcreteCategory.congr_hom ht s
    exact hh

variable [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]

def lift {M N : SheafOfModules.{u} R} (f : (functor α).obj M ⟶ (functor α).obj N) :
    M ⟶ N :=
  ⟨(PresheafOfModules.restrictHomEquivOfIsLocallySurjective α (M₁ := M.val) N.isSheaf).symm
    (toHom (M := underlying α M) (N := underlying α N) f.hom)⟩

theorem map_lift {M N : SheafOfModules.{u} R} (f : (functor α).obj M ⟶ (functor α).obj N) :
    (functor α).map (lift α f) = f := by
  apply Sheaf.hom_ext
  exact congrArg ofHom
    ((PresheafOfModules.restrictHomEquivOfIsLocallySurjective α (M₁ := M.val) N.isSheaf).apply_symm_apply
      (toHom (M := underlying α M) (N := underlying α N) f.hom))

instance full : (functor α).Full where
  map_surjective f := ⟨lift α f,map_lift α f⟩

end ANNS.ChapterII.SheafModules.ConstantRing
