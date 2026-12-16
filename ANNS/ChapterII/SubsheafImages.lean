module

public import ANNS.ChapterII.SheafModuleCriteria
public import Mathlib.CategoryTheory.Subobject.Basic

/-! # ANNS II.3.59. Monomorphisms, their image subsheaf and the corresponding subobject -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {G F : SheafOfModules.{u} R} (i : G ⟶ F) [Mono i]

def remark_3_59 : G ≅ image i := (imageMonoIsoSource i).symm

theorem remark_3_59_comm : (remark_3_59 i).hom ≫ image.ι i = i :=
  imageMonoIsoSource_inv_ι i

theorem remark_3_59_subobject : Subobject.mk i = Subobject.mk (image.ι i) :=
  Subobject.mk_eq_mk_of_comm _ _ (remark_3_59 i) (remark_3_59_comm i)

/-- On any open, the source is linearly isomorphic to the literal range. -/
def remark_3_59_range (U : Opens X) :
    (G.val.obj (op U)) ≃ₗ[R.obj.obj (op U)] LinearMap.range (i.val.app (op U)).hom :=
  LinearEquiv.ofInjective _ ((SheafModules.mono_iff_sections_injective R i).mp inferInstance U)

end ANNS.ChapterII
